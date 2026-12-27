import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s33630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 57349) (lf 57349)) (node (lf 3825541159) (lf 918817892102406168) (lf 3825541159) (lf 3825541159)) (node (lf 112713432342661) (lf 8855355999663247949896) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 1153055654421626892) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325701) (lf 3408255) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026049810471) (lf 7896125290236420390952) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 1130494775330652172) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 936857579513495584) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268876947) (lf 1008913530592428078) (lf 10268876947) (lf 10268876947)) (node (lf 30239992635415) (lf 7084360467899201519662) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309215443) (lf 1130538757407031332) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 1153030368606601272) (lf 7986913395) (lf 7986913395))) (node (node (lf 14765490324) (lf 1135039060579942512) (lf 14765490324) (lf 14765490324)) (node (lf 1548459) (lf 9298077846437966217268) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 6789041405042750504968) (lf 1728715) (lf 1728715)) (lf 9445872513900345000124))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 8855401009271242670104) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575462789314) (lf 1008918473160114252) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 1153052356020912142) (lf 15369543845) (lf 15369543845))) (node (node (lf 909820592747806859) (lf 1080971123154092056) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 925743) (lf 6715398563727063498796) (lf 925743) (lf 925743)) (node (lf 130306155323589) (lf 1130512367651176462) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 1108016358136594464) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832446984211) (lf 1080971125167358006) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 7822284274044454305838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 1130533261190987832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 8781587035567761784900) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351843) (lf 7822194189957278826520) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 7896071254737473241142) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 6789140484234552836104) (lf 16980353237) (lf 16980353237)) (lf 141303352131776))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 7527055300772736909352) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 1135024762163740750) (lf 5436416069) (lf 5436416069)) (node (lf 16577847527) (lf 7674674279463350894614) (lf 16577847527) (lf 16577847527))) (node (node (lf 122893) (lf 1008913530189774888) (lf 122893) (lf 122893)) (node (lf 16308953267) (lf 7896026213243641315372) (lf 16308953267) (lf 16308953267)) (node (lf 61028197523471) (lf 1130534358286712852) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 8560181053094384680996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145171) (lf 918844286085726280) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542185) (lf 963865983540903982) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951382) (lf 1130533262130511942) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986896951) (lf 1153052359779008582) (lf 7986896951) (lf 7986896951))) (node (node (lf 125906229502117) (lf 6715425574329711493144) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 1080963973643878454) (lf 12953575607) (lf 12953575607)) (node (lf 6510223393) (lf 7674737322161552801800) (lf 6510223393) (lf 6510223393)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3309935) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 7896026211044618059816) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 1130485978969063432) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461608) (lf 1107976775717404704) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1204243) (lf 1008913530458210348) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 8855337969871575646252) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553901350691461298487368) (lf 138002668584992) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584194641) (lf 1153029267886997542) (lf 7584194641) (lf 7584194641))) (node (node (lf 2214797321) (lf 116561319460942) (lf 2214797321) (lf 2214797321)) (node (lf 106115288703129) (lf 8264961099116549947444) (lf 106115288703129) (lf 106115288703129)) (node (lf 696345) (lf 140754334580840) (lf 696345) (lf 696345)) (node (lf 7852597305) (lf 1153052362329145452) (lf 7852597305) (lf 7852597305))) (node (node (lf 127005338443943) (lf 8855256894083166552088) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441906360) (lf 8265060184905422045248) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876163) (lf 639588115048153100) (lf 1876163) (lf 1876163)) (lf 3457321)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 8855355973274968883224) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 1008916274136858696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 1071934784021987342) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803497552822404) (lf 3539327) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384938639) (lf 1008898681950814248) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 1130517865075179532) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 140750776483872) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268876933) (lf 864790095440904244) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 7896017207143898185774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852433477) (lf 1130512369261789222) (lf 7852433477) (lf 7852433477)) (node (lf 16577880275) (lf 1153035866164822072) (lf 16577880275) (lf 16577880275))) (node (node (lf 14966513807) (lf 7822176175558769311768) (lf 14966513807) (lf 14966513807)) (node (lf 2056383) (lf 7896161325630509187124) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 666607513789169672) (lf 1810525) (lf 1810525)) (lf 210014640652350))) (node (node (node (lf 4630585349) (lf 3490125) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160359) (lf 9298239960631389061144) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575395639430) (lf 8855392030659290234956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 1098959680723746836) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758472331) (lf 810740302842593320) (lf 13758472331) (lf 13758472331)) (node (lf 7583834157) (lf 7822203208151649861676) (lf 7583834157) (lf 7583834157)) (node (lf 130305886822541) (lf 1130537656418992142) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 140753998102560) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10256777044238822162438) (lf 918841539252813888) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 9298023799943902789678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839052823) (lf 140749836845083) (lf 5839052823) (lf 5839052823)) (node (lf 1135041812513980596) (lf 1153051260133146692) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1351717) (lf 9297933715856727310360) (lf 1351717) (lf 1351717)) (node (lf 1548469) (lf 7527172402059630149686) (lf 1548469) (lf 1548469)) (node (lf 2072797) (lf 9002758780282980319240) (lf 2072797) (lf 2072797)) (lf 3219847))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 8264925063722461151272) (lf 15772000427) (lf 15772000427)) (node (lf 4899512329) (lf 8855401042256591503444) (lf 4899512329) (lf 4899512329)) (node (lf 16577781927) (lf 1153056754604359702) (lf 16577781927) (lf 16577781927))) (node (node (lf 270351) (lf 783720904101576748) (lf 270351) (lf 270351)) (node (lf 31339638464533) (lf 7379562415175108132908) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412365) (lf 1130504671606538262) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436268718) (lf 8781587017975575740452) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 7896026202252887867526) (lf 954873085252239432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 8265096203806836424750) (lf 3825639449) (lf 3825639449)) (node (lf 6510272597) (lf 140754334302278) (lf 6510272597) (lf 6510272597)) (node (lf 135805928259766) (lf 9076843033735778336848) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 8412490009117514285188) (lf 7822230218754297856024) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564855) (lf 8855401025763917086774) (lf 1564855) (lf 1564855)) (node (lf 123709958095056) (lf 8560226073697495678984) (lf 123709958095056) (lf 123709958095056)) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 7822284270745919422504) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 1130504670667014152) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1080992018976014504) (lf 1044936275599491104) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10134659219) (lf 810743601377476654) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 8855355984270085161004) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353737) (lf 138005084799008) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 9076861025044543668262) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715094462613) (lf 963886881576763476) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992488) (lf 7822284277342989189172) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778333) (lf 140754334613612) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 1153056760912593012) (lf 2056435) (lf 2056435))) (node (node (lf 127005875364007) (lf 864774696573861912) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 1008911876090347584) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 936825693675978764) (lf 1892547) (lf 1892547)) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 1008889885857792024) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821735768226848834) (lf 8265096218100487585864) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443580645) (lf 7674593210272011567118) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812294652502148) (lf 783715955561054232) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176664260750) (lf 8855392010868080934952) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551661581) (lf 1130537656284774412) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1107999865461932064) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136316053) (lf 1080962877555081268) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957911) (lf 7379517380278345973806) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319301) (lf 1130534359494672422) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389566579) (lf 9076897063737167347768) (lf 8389566579) (lf 8389566579))) (node (node (lf 14899724430) (lf 9297915701458217795608) (lf 14899724430) (lf 14899724430)) (node (lf 1126004373065187498) (lf 8855401024664405458996) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6241820749) (lf 9002686722688942260232) (lf 6241820749) (lf 6241820749)) (lf 141304224686305))) (node (node (node (lf 4630683653) (lf 3211601) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 7379472340983537303592) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 9298122895628379537484) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 8560181044298291658772) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758734477) (lf 900812295390167080) (lf 13758734477) (lf 13758734477)) (node (lf 925761) (lf 9297942734051098345516) (lf 925761) (lf 925761)) (node (lf 8707800064226900869260) (lf 1130493676355878932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 9002758795676143108132) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893319) (lf 963875884313002048) (lf 10268893319) (lf 10268893319)) (node (lf 31339772813337) (lf 8265042160611307880494) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426780905495) (lf 1130531062973005892) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041811574325428) (lf 8781587036667273412678) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 88255274378863047984037892) (lf 7379481339386699038744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2072765) (lf 8855337975369133785142) (lf 2072765) (lf 2072765)) (node (lf 794719) (lf 7674674271766769500168) (lf 794719) (lf 794719)) (lf 3178761))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 7084360464600666636328) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 8855446079352376918102) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 1044925280483049504) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435924489) (lf 878307491996762156) (lf 5435924489) (lf 5435924489)) (node (lf 93091568025198314593337380) (lf 8265006130714777223212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192783) (lf 1130537656955863062) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 8707908128071660404772) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910037) (lf 1080973874818842696) (lf 1677910037) (lf 1677910037)) (node (lf 3825541145) (lf 8855401021365870575662) (lf 3825541145) (lf 3825541145)) (node (lf 794711) (lf 1130537660848177232) (lf 794711) (lf 794711)) (node (lf 1112522164304265398) (lf 9076870055333542608976) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30239724216359) (lf 9297969744653746339864) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362543137) (lf 7527172407557188288576) (lf 4362543137) (lf 4362543137)) (node (lf 140752589652176) (lf 9076842994153359736840) (lf 140752589652176) (lf 140752589652176)) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 1062944631225090188) (lf 7527172394363048755240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044949476249747592) (lf 1130531058946473992) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726091) (lf 1107986671322202144) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 900815593925050414) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 7896161321232462676012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430988) (lf 1130494776941264932) (lf 131956429430988) (lf 131956429430988)) (node (lf 141303419347177) (lf 7305793459875714990136) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84122707067016) (lf 1135023667417153620) (lf 84122707067016) (lf 84122707067016)) (node (lf 864792845361676440) (lf 9298023803242437673012) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 12765570287955020955674) (lf 1108019656671526939) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 1711436585663037500)) (node (node (lf 8486285992611741450374) (lf 8855301930079440338968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 8855392024062220468288) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 7305739392490930634764) (lf 1925283) (lf 1925283)) (lf 3359031)))) (node (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 8265096191712208519192) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768159698950) (lf 8855401035659521736776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 8781587005880947834894) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 954870333587488792) (lf 11476770955) (lf 11476770955)) (node (lf 385069) (lf 9298122875837170237480) (lf 385069) (lf 385069)) (node (lf 100344827939109294114897932) (lf 1130493675953225742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823949) (lf 1108013059601661984) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136283269) (lf 900827140072210486) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 8264961095818015064110) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 1130511270958104632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852433461) (lf 8560181070686570725444) (lf 7852433461) (lf 7852433461))) (node (node (lf 6510092321) (lf 7084324427007554584600) (lf 6510092321) (lf 6510092321)) (node (lf 4094074925) (lf 9298239976024551850036) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 828737101985218568) (lf 15101305037) (lf 15101305037)) (lf 141304157569248))) (node (node (node (lf 11074084997) (lf 3539291) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 8855211866882985787432) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120453641) (lf 1080980466318344270) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 891795194289324054) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863536651) (lf 92364211552291) (lf 43433863536651) (lf 43433863536651)) (node (lf 12282405043) (lf 7896017206044386557996) (lf 12282405043) (lf 12282405043)) (node (lf 44535523106831) (lf 1130512368053829652) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 7305793448880598712356) (lf 7584210991) (lf 7584210991))) (node (node (lf 118207768879239) (lf 1080969474624847936) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543159) (lf 7896125293534955274286) (lf 4362543159) (lf 4362543159)) (node (lf 135804653068439) (lf 1130538759554515012) (lf 135804653068439) (lf 135804653068439)) (node (lf 974951) (lf 1153049061244076102) (lf 974951) (lf 974951))) (node (node (lf 125905692598437) (lf 7895990173451506008088) (lf 125905692598437) (lf 125905692598437)) (node (lf 532543) (lf 8265060179407863906358) (lf 532543) (lf 532543)) (node (lf 15101321431) (lf 7305793433487435923464) (lf 15101321431) (lf 15101321431)) (lf 3457291))) (node (node (node (lf 2617434119) (lf 3309933) (lf 2617434119) (lf 2617434119)) (node (lf 4094009381) (lf 7896017203845363302440) (lf 4094009381) (lf 4094009381)) (node (lf 110514274869385) (lf 137999849668635) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 828753594659684384) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5436088329) (lf 918841537910636588) (lf 5436088329) (lf 5436088329)) (node (lf 101716973740197) (lf 900814488709169196) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 137999849668640) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211049) (lf 1153055656032239652) (lf 7584211049) (lf 7584211049))) (node (node (lf 2214797333) (lf 1008918479804039244) (lf 2214797333) (lf 2214797333)) (node (lf 106115288719529) (lf 7084369478396991160372) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510256201) (lf 1130533264412213352) (lf 6510256201) (lf 6510256201)) (node (lf 974953) (lf 1153056758496673872) (lf 974953) (lf 974953))) (node (node (lf 88859811120682653817520134) (lf 819738700300075032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151800) (lf 9298059838636526469184) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 1153052355618258952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227943))) (node (node (node (lf 79791760605869319544422404) (lf 3506557) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 8855337967672552390696) (lf 1433647) (lf 1433647)) (node (lf 5302214667) (lf 1130538755527983112) (lf 5302214667) (lf 5302214667)) (node (lf 1941613) (lf 1044942872669356064) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 107214061289518) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 8855401020266358947884) (lf 1499191) (lf 1499191)) (node (lf 7718215763) (lf 1130531060825522212) (lf 7718215763) (lf 7718215763)) (node (lf 1153054011731837160) (lf 1153029269094957112) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 221203) (lf 1080987068958376032) (lf 221203) (lf 221203)) (node (lf 417835) (lf 8265042163909842763828) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 630578716770140168) (lf 2056413) (lf 2056413)) (lf 141304224719085)) (node (node (lf 2751782949) (lf 7822320290746845429784) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 9298122889031309770816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1153022669072302092) (lf 1876069) (lf 1876069)) (lf 3473723))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 7822338305145354944536) (lf 2751782921) (lf 2751782921)) (node (lf 8412670172896167502018) (lf 9298077857433082495048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 747675606019473422) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261111941) (lf 3441023) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026049777679) (lf 8265060171711282511912) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 1130504670935449612) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 1044943972181000224) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516071190675) (lf 1080959579020197934) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307581975) (lf 7379508373079091216430) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 140754334023716) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 8560226100085774745656) (lf 16577896691) (lf 16577896691))) (node (node (lf 14765490316) (lf 6346436649659320827928) (lf 14765490316) (lf 14765490316)) (node (lf 2056381) (lf 963869282075787316) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 7674485120582419595272) (lf 2056403) (lf 2056403)) (lf 9445872513899808129212))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 9298122867041077215256) (lf 92919941079177) (lf 92919941079177)) (node (lf 963880284776317062) (lf 1080976068271784012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 9076897040647423164430) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155085) (lf 1134996726496591896) (lf 1155085) (lf 1155085)) (node (lf 368681) (lf 7084333445201925619756) (lf 368681) (lf 368681)) (node (lf 114912724033677) (lf 1130517865209397262) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 140753461166112) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256777027746147745798) (lf 900825489529700416) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653869361651925158) (lf 7896071250339426730030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 1130534360702631992) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664461493) (lf 1153035866970128452) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368227) (lf 7895981166252251250712) (lf 1368227) (lf 1368227)) (node (lf 1581245) (lf 8265006136212335362102) (lf 1581245) (lf 1581245)) (node (lf 1810645) (lf 7674584199774221926408) (lf 1810645) (lf 1810645)) (lf 1157563658807279808))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 783718699374067752) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 1080987063388209230) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 9076861016248450646038) (lf 16040911047) (lf 16040911047))) (node (node (lf 2214715401) (lf 1080971124227833896) (lf 2214715401) (lf 2214715401)) (node (lf 16308920467) (lf 8264961094718503436332) (lf 16308920467) (lf 16308920467)) (node (lf 100948774286038799349235726) (lf 1130537656821645332) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957436268774) (lf 1153030367264423972) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12282159239) (lf 918844288233209928) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 1008901980485697582) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108003719927611542) (lf 1130534361642156102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986667575) (lf 9076897071433748742214) (lf 7986667575) (lf 7986667575))) (node (node (lf 125905692565637) (lf 7084360455804573614104) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 8265096208204882935862) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600452128) (lf 8560181037701221892104) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162391))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 8264961092519480180776) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 137997836353544) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855486620552901755048) (lf 140748628738080) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1543675923) (lf 1080958479508570156) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 9298059827641410191404) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 138004279394336) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584161873) (lf 7674737338654227218470) (lf 7584161873) (lf 7584161873))) (node (node (lf 3825475609) (lf 123158389325902) (lf 3825475609) (lf 3825475609)) (node (lf 101716973658265) (lf 8855256909476329340980) (lf 101716973658265) (lf 101716973658265)) (node (lf 794697) (lf 1130534364192292972) (lf 794697) (lf 794697)) (node (lf 958521) (lf 9076897092324469669996) (lf 958521) (lf 958521))) (node (node (lf 100616656707719) (lf 9297978751853001097240) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 9298077853035035983936) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 738667307118886924) (lf 1876131) (lf 1876131)) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 9298077831044803428376) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 1080973869248528456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 1107963581577822222) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812293645844612) (lf 116561319460899) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855780147877691534) (lf 1080956277062484008) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162573) (lf 1130531059214909452) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 1044949469739221024) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12147957909) (lf 900827139937992756) (lf 12147957909) (lf 12147957909)) (node (lf 93696104703966975552176150) (lf 8264952088618760306734) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5704818709) (lf 1130517866820010022) (lf 5704818709) (lf 5704818709)) (node (lf 16577880243) (lf 9076843020541638803512) (lf 16577880243) (lf 16577880243))) (node (node (lf 12751913102) (lf 7895963151853741735960) (lf 12751913102) (lf 12751913102)) (node (lf 1466539) (lf 8265096207105371308084) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 6789068426640514777096) (lf 6510321749) (lf 6510321749)) (lf 210014640521278))) (node (node (node (lf 2483134469) (lf 3359055) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 6420241649148895789096) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 9298113888429124780108) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 1107966880112705556) (lf 7047274567) (lf 7047274567))) (node (node (lf 11610988677) (lf 819747502097350696) (lf 11610988677) (lf 11610988677)) (node (lf 925741) (lf 7895990184446622285868) (lf 925741) (lf 925741)) (node (lf 130306960629901) (lf 1130538755930636302) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167084) (lf 6789149506826970382372) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268893331) (lf 105564055650368) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 900815588220796974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986667543) (lf 140754334187576) (lf 7986667543) (lf 7986667543)) (node (lf 1135041812513849524) (lf 9076870048736472842308) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 29140078370853) (lf 6641611576436974796824) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091061) (lf 7822320307239519846454) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 9076545756577952743432) (lf 1826911) (lf 1826911)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 8855220874082240544808) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 9298122900026426048596) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 747687700647411744) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436088335) (lf 810742501865848876) (lf 5436088335) (lf 5436088335)) (node (lf 64325255864357) (lf 864785691690139692) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843434573) (lf 1130511268676403222) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436235950) (lf 9002947946860493013028) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1253401) (lf 963880282359513160) (lf 1253401) (lf 1253401)) (node (lf 35737953443865) (lf 8855392014166615818286) (lf 35737953443865) (lf 35737953443865)) (node (lf 712789) (lf 1130531063778312272) (lf 712789) (lf 712789)) (node (lf 135805928128694) (lf 9003074071839315427408) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 8412526037914533249156) (lf 7896017195049270280216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564847) (lf 8855446061760190873654) (lf 1564847) (lf 1564847)) (node (lf 140752589668572) (lf 8781587002582412951560) (lf 140752589668572) (lf 140752589668572)) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884109) (lf 7896071247040891846696) (lf 130304812884109) (lf 130304812884109)) (node (lf 936859236700815496) (lf 1130511267736879112) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1925227) (lf 1062950674377408544) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 819750800632234030) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 954857684640317484) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080987069898653896) (lf 135247849324571) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363561) (lf 9076870032243798425638) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715094462601) (lf 1008922877850550356) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992472) (lf 7896071253637961613364) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761931) (lf 1130537662861443182) (lf 761931) (lf 761931)) (lf 2056427)) (node (node (lf 127005338427527) (lf 7822284261949826400280) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663171) (lf 1135012667535769664) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1098955282677235724) (lf 1892515) (lf 1892515)) (lf 3391797)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 1080947480969461784) (lf 31338833158153) (lf 31338833158153)) (node (lf 98530627489893313900199942) (lf 8855392028460266979400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241477) (lf 1153012773601722382) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 810737553325326360) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 9298113868637915480104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344237589254090412032012) (lf 1130538755796418572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 140751447654432) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147925125) (lf 1080971125033140276) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091751) (lf 819750794927980590) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206597) (lf 1130537658029604902) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329415253) (lf 1153055657374416952) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 122058542596238) (lf 6420241640352802766872) (lf 122058542596238) (lf 122058542596238)) (node (lf 4362575925) (lf 9298122882434240004148) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 9076473698983914684424) (lf 8389369941) (lf 8389369941)) (lf 141304224686273))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 774711500119310376) (lf 128105521160329) (lf 128105521160329)) (node (lf 40136939708425) (lf 8855446073854818779212) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 9076861015148939018260) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828891447050372) (lf 900827139132686376) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124835161132335144) (lf 7084360466799689891884) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 8707854107422429315212) (lf 1130494775867523092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 7674674287159932289060) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12282175639) (lf 963877535526600768) (lf 12282175639) (lf 12282175639)) (node (lf 3825655861) (lf 8855337970971087274030) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 1130533261996294212) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 9002947965552190685254) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414891845003001860) (lf 7527055291976643887128) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 9298059833138968330294) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 8560117987306438590472) (lf 6376054863) (lf 6376054863)) (lf 3211529))) (node (node (node (lf 1543626759) (lf 3342697) (lf 1543626759) (lf 1543626759)) (node (lf 3020251173) (lf 7379508369780556333096) (lf 3020251173) (lf 3020251173)) (node (lf 7047028745) (lf 9298167937122211463254) (lf 7047028745) (lf 7047028745)) (node (lf 132506789404873) (lf 1062939679260966944) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 270349) (lf 900814494413422636) (lf 270349) (lf 270349)) (node (lf 93091568025198314593337364) (lf 8855301941074556616748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223439) (lf 1130538756467507222) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946257) (lf 9076861023945032040484) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301641) (lf 1135017070347386952) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719541) (lf 9298122879135705120814) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272537) (lf 1130538760359821392) (lf 6510272537) (lf 6510272537)) (node (lf 7986913385) (lf 1153052360450097232) (lf 7986913385) (lf 7986913385))) (node (node (lf 88858040197222780681601030) (lf 7084369463003828371480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11806208975238779568160) (lf 900825483825446976) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 843877) (lf 9076861008551869251592) (lf 843877) (lf 843877)) (lf 3326245))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674252) (lf 900812289685913640) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044949476249731208) (lf 1130533257969762312) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726059) (lf 140749836845088) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161436819) (lf 900827139535339566) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 8265096202707324796972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131956429430984) (lf 1130504672546062372) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057856721) (lf 7674728341350577111096) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101165338640532) (lf 1008923977362178134) (lf 101165338640532) (lf 101165338640532)) (node (lf 516157) (lf 7527172400960118521908) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 1130538762775740532) (lf 1827037) (lf 1827037)) (lf 1711436585662906428)) (node (node (lf 8486322021408760414342) (lf 9298023787849274884120) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 9298113881832055013440) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 7674674273965792755724) (lf 1990851) (lf 1990851)) (lf 3424567)))) (node (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 7046766601) (lf 8855392002071987912728) (lf 7046766601) (lf 7046766601)) (node (lf 127008023060679) (lf 9298239987019668127816) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 9076734911060837531662) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 963877532842246168) (lf 13624254603) (lf 13624254603)) (node (lf 7583686701) (lf 8855446054063609479208) (lf 7583686701) (lf 7583686701)) (node (lf 114912724082829) (lf 1130494775464869902) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823917) (lf 1099008059235991584) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230218758660702340) (lf 963877534855512118) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 8855256906177794457646) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 1130512370469748792) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329169461) (lf 1153030369411907652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1297089473536073752) (lf 7379472332187444281368) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 8389107765) (lf 7379562420672666271798) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 936823494652723208) (lf 16980386013) (lf 16980386013)) (lf 141304157569216))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 6715398561528040243240) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7047028807) (lf 1135023662652096590) (lf 7047028807) (lf 7047028807)) (node (lf 16577798375) (lf 1107967979624333334) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 954855490918711336) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 8264952087519248678956) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806735) (lf 1130517865612050452) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449731119) (lf 7674728330355460833316) (lf 7449731119) (lf 7449731119))) (node (node (lf 118209782161559) (lf 1080971125838446656) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772715033) (lf 8265060175009817395246) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116066455) (lf 140754334285892) (lf 135804116066455) (lf 135804116066455)) (node (lf 974935) (lf 9076861042636729712710) (lf 974935) (lf 974935))) (node (node (lf 99517145063557) (lf 8264925054926368129048) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309039) (lf 8855355989767643299894) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 7674728314962298044424) (lf 1843423) (lf 1843423)) (lf 3457297))) (node (node (node (lf 4764917767) (lf 3162479) (lf 4764917767) (lf 4764917767)) (node (lf 3020201997) (lf 8264952085320225423400) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035271) (lf 1130480481410842632) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388457) (lf 936839987327189024) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 663561) (lf 94568939372588) (lf 663561) (lf 663561)) (node (lf 101716973740181) (lf 7822320301741961707564) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 138001057775648) (lf 6510223437) (lf 6510223437)) (node (lf 7584211025) (lf 8560118003799113007142) (lf 7584211025) (lf 7584211025))) (node (node (lf 31337759285257) (lf 1080976071694614604) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 7379517383576880857140) (lf 106115288719513) (lf 106115288719513)) (node (lf 794709) (lf 1130534363923857512) (lf 794709) (lf 794709)) (node (lf 7986815033) (lf 9003074085033454960744) (lf 7986815033) (lf 7986815033))) (node (node (lf 88859811120685952352403462) (lf 7822239225953552613400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 918839882334961728) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 9076897037348888281096) (lf 1892581) (lf 1892581)) (lf 3260711))) (node (node (node (lf 92919001325703) (lf 3539325) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154436111) (lf 9298059825442386935848) (lf 3154436111) (lf 3154436111)) (node (lf 15772262603) (lf 140754333794312) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 1098986069003108384) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10182981044251920580612) (lf 954858789453594670) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772796967) (lf 9298122878036193493036) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933395) (lf 1130533259848810532) (lf 5704933395) (lf 5704933395)) (node (lf 1085498367919587536) (lf 7674737348549831868472) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12684796045) (lf 1135030262339436640) (lf 12684796045) (lf 12684796045)) (node (lf 11584834534455200006170) (lf 8855337974269622157364) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827027) (lf 6789032397843495747592) (lf 1827027) (lf 1827027)) (lf 141304224719069)) (node (node (lf 31338833174565) (lf 7896107267041817853976) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 8855446067257749012544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 8560181039900245147660) (lf 7315726437) (lf 7315726437)) (lf 3522875))))) (node (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 7046766631) (lf 7896125281440327368728) (lf 7046766631) (lf 7046766631)) (node (lf 7822338331541218279556) (lf 954873077803106376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 828740400520101902) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218744414351) (lf 8855355982071061905448) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 1130511268005314572) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 1098987168514752544) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147925139) (lf 1080971124630487086) (lf 12147925139) (lf 12147925139)) (node (lf 65424633159703) (lf 810743595673223214) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309182611) (lf 1130504672680280102) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 9002947957855609290808) (lf 16443662547) (lf 16443662547))) (node (node (lf 120958896734348) (lf 6715371531134182948888) (lf 120958896734348) (lf 120958896734348)) (node (lf 1564851) (lf 1008905279020580916) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 9002650693891923230728) (lf 2056395) (lf 2056395)) (lf 9335178535360133824700))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402149) (lf 8855446045267516456984) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035937878814244998) (lf 7896161338824648720460) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 828743699054985236) (lf 1892455) (lf 1892455))) (node (node (lf 5167751181) (lf 774711505823563816) (lf 5167751181) (lf 5167751181)) (node (lf 7583670313) (lf 7379481350381815316524) (lf 7583670313) (lf 7583670313)) (node (lf 130306155323533) (lf 1130531059349127182) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 1108019656671526944) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517546404981246148614) (lf 900827140743299136) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 8265006131814288850990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1130537659237564472) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 1153049061109858372) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1400995) (lf 8264916047727113371672) (lf 1400995) (lf 1400995)) (node (lf 16980123837) (lf 8855301946572114755638) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 9002749773083725561864) (lf 16980353229) (lf 16980353229)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 7822203205952626606120) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 1135030259721961550) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 9076870023447705403414) (lf 16040911015) (lf 16040911015))) (node (node (lf 122889) (lf 1134999476013858856) (lf 122889) (lf 122889)) (node (lf 8929043885775664726162) (lf 8855256905078282829868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929465358) (lf 1130538756333289492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796782) (lf 8560226089090658467876) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14429642887) (lf 109962102161480) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 1080959575597367342) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553853078) (lf 1130537660177088582) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135805189939383) (lf 1153056757825585222) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6641602578041397330052) (lf 7527082313574408159256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581247) (lf 8855392018564662329398) (lf 1581247) (lf 1581247)) (node (lf 141302345490641) (lf 9076689871766028861448) (lf 141302345490641) (lf 141302345490641)) (lf 3277079))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 7379562412976084877352) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 1130493675550572552) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 891813885987192864) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3422740499) (lf 1080971124496269356) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 918828887218683948) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579145) (lf 138004547862560) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 8560181054193896308774) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825410057) (lf 131954482479182) (lf 3825410057) (lf 3825410057)) (node (lf 106115288604825) (lf 7527136372163099492404) (lf 106115288604825) (lf 106115288604825)) (node (lf 794649) (lf 1130537662727225452) (lf 794649) (lf 794649)) (node (lf 860217) (lf 1153055660864077932) (lf 860217) (lf 860217))) (node (node (lf 127005875314855) (lf 7379562404179991855128) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 954868679756595264) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 747674506507845644) (lf 1925351) (lf 1925351)) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 954846689524039704) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 1135017065582280776) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 140747018076174) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793297612932) (lf 756694357796782104) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176664260774) (lf 7896161319033439420456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59929625468997) (lf 1130533258238197772) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873101) (lf 1071971067906097184) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14295441557) (lf 954862087988478004) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407757334) (lf 9297969756748374245422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852433429) (lf 1130531060959739942) (lf 7852433429) (lf 7852433429)) (node (lf 9224480056519836713138) (lf 9003074058645175894072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14899396750) (lf 8264898033328603856920) (lf 14899396750) (lf 14899396750)) (node (lf 2056371) (lf 8855392017465150701620) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 675614713043927048) (lf 6510321741) (lf 6510321741)) (lf 210014103650366))) (node (node (node (lf 4630618117) (lf 3408207) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 6641602578033813061672) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 8265105227498765598796) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 7674584206371291693076) (lf 7047274535) (lf 7047274535))) (node (node (lf 13758472325) (lf 864783498371137576) (lf 13758472325) (lf 13758472325)) (node (lf 532521) (lf 8264925065921484406828) (lf 532521) (lf 532521)) (node (lf 8707854109071898132676) (lf 140754333843470) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 7674593222366639472676) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615582834835) (lf 107215269249088) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 7822320302841473335342) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 1130512371275055172) (lf 47834326425623) (lf 47834326425623)) (node (lf 1103514964915290292) (lf 8560226107782356140102) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88253503491431971867082756) (lf 6715398552731947221016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548461) (lf 7896107283534492270646) (lf 1548461) (lf 1548461)) (node (lf 6510338135) (lf 7231952413996934955016) (lf 6510338135) (lf 6510338135)) (lf 3482023))) (node (node (node (lf 1543577607) (lf 3211625) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 9297942731852075089960) (lf 15772016811) (lf 15772016811)) (node (lf 7047094345) (lf 8855446078252865290324) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266164902) (lf 828752495148040224) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 663567) (lf 819749701120606252) (lf 663567) (lf 663567)) (node (lf 64325255864341) (lf 7822284272944942678060) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436465229) (lf 1130512368188047382) (lf 5436465229) (lf 5436465229)) (node (lf 131407344877742) (lf 9076734923155465437220) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13745439023113) (lf 963880284506996808) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543145) (lf 9298113871936450363438) (lf 4362543145) (lf 4362543145)) (node (lf 5839167513) (lf 1130533262801600592) (lf 5839167513) (lf 5839167513)) (node (lf 1112522164304265398) (lf 9076861048134287851600) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8412526040113556504708) (lf 8264952076524132401176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 9298167919530025418806) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 9076734907762302648328) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227941))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 846771849111306380) (lf 8265006128515753967656) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560226109437932765320) (lf 1130512367248523272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 1071957873766367264) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 878301994572759086) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 963864884029276204) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 138005219033120) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192074449) (lf 1153052357631524902) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101715094446217) (lf 1080980471888609364) (lf 101715094446217) (lf 101715094446217)) (node (lf 833265998702641304) (lf 8265006135112823734324) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 761883) (lf 1130538762373087342) (lf 761883) (lf 761883)) (lf 2072701)) (node (node (lf 127005875298439) (lf 7896071238244798824472) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728707) (lf 7896161332227578953792) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1107962482066194444) (lf 1990891) (lf 1990891)) (lf 3424565)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 1134990677303214104) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217785703672605851654) (lf 9298113886230101524552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 7674674275065304383502) (lf 15638241445) (lf 15638241445))) (node (node (lf 80396297311661228071944203) (lf 864780748853870616) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8781505959233624260750) (lf 8265105207707556298792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 140754333827084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 1071984262045827104) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295408773) (lf 1135006073083625524) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 7822239238048180518958) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206549) (lf 1130538757541249062) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566549) (lf 1153056756886061112) (lf 8389566549) (lf 8389566549))) (node (node (lf 4362346521) (lf 6641602569237720039448) (lf 4362346521) (lf 4362346521)) (node (lf 4362575917) (lf 8855446060660679245876) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 738665108095631368) (lf 8389369933) (lf 8389369933)) (lf 141304224555201))) (node (node (node (lf 9463472261) (lf 3473755) (lf 9463472261) (lf 9463472261)) (node (lf 828755251310133384) (lf 7895981175048344272936) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436416071) (lf 9298167931624653324364) (lf 5436416071) (lf 5436416071)) (node (lf 7986798631) (lf 9076897043945958047764) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 918826688060915747) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 7379508371979579588652) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 1130504671472320532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 8560118002699601379364) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 1008911880586788928) (lf 14429659287) (lf 14429659287)) (node (lf 35737953558569) (lf 9298059828740921819182) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116164759) (lf 1130534361507938372) (lf 135804116164759) (lf 135804116164759)) (node (lf 974963) (lf 1153035867104346182) (lf 974963) (lf 974963))) (node (node (lf 99517413531813) (lf 783709903281045528) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 7822338321638029361206) (lf 4362592311) (lf 4362592311)) (node (lf 778327) (lf 8781478916191355863048) (lf 778327) (lf 778327)) (lf 3293449))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 24741897609229) (lf 7527082322370501181480) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 9298239994716249522262) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404841) (lf 1098968476816801824) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 663565) (lf 900827139401121836) (lf 663565) (lf 663565)) (node (lf 93091568007182266614972436) (lf 9298023798844391161900) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7583965263) (lf 140754333909014) (lf 7583965263) (lf 7583965263)) (node (lf 7584211053) (lf 9076870031144286797860) (lf 7584211053) (lf 7584211053))) (node (node (lf 1677910025) (lf 112163272900684) (lf 1677910025) (lf 1677910025)) (node (lf 101717107974313) (lf 8855446057362144362542) (lf 101717107974313) (lf 101717107974313)) (node (lf 712777) (lf 140751447654427) (lf 712777) (lf 712777)) (node (lf 974965) (lf 9076897076931306881104) (lf 974965) (lf 974965))) (node (node (lf 88859811120685952419553314) (lf 7379517368183718068248) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 141300197744825) (lf 8265042170506912530496) (lf 141300197744825) (lf 141300197744825)) (node (lf 876645) (lf 1153051256106614792) (lf 876645) (lf 876645)) (lf 3162407))) (node (node (node (lf 2751668233) (lf 3441021) (lf 2751668233) (lf 2751668233)) (node (lf 8707709974640019669132) (lf 7822320299542938452008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 1130534357481406472) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 891820483057057824) (lf 16040943787) (lf 16040943787))) (node (node (lf 945853788350218387) (lf 918829992434565166) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857884217955877012) (lf 9298113870836938735660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898653896) (lf 1130511269615927332) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419347153) (lf 8560172056890246201400) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101165338640520) (lf 1080981571400237142) (lf 101165338640520) (lf 101165338640520)) (node (lf 499763) (lf 900818886755680308) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 140754334679156) (lf 1810643) (lf 1810643)) (lf 1711436585126035516)) (node (node (lf 8486322024707295297670) (lf 7527172385566955733016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 8265105220901695832128) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 8560117989505461846028) (lf 1990819) (lf 1990819)) (lf 3359035)))) (node (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 57728185999369) (lf 9298113859841822457880) (lf 57728185999369) (lf 57728185999369)) (node (lf 118210990497927) (lf 954875276826361932) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 9076861011850404134926) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 1008895936929988632) (lf 11476787339) (lf 11476787339)) (node (lf 385065) (lf 9298167911833444024360) (lf 385065) (lf 385065)) (node (lf 112713566560397) (lf 1130504671069667342) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 1108015258624950304) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 1008913531129298998) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 7379562416274619760686) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364884) (lf 1130517868027969592) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576213) (lf 8560226106682844512324) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 303139) (lf 7527046284777389129752) (lf 303139) (lf 303139)) (node (lf 8389107757) (lf 864791189248278582) (lf 8389107757) (lf 8389107757)) (node (lf 1843421) (lf 1107960283042938888) (lf 1843421) (lf 1843421)) (lf 141304157438144))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 7084333443002902364200) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 4899528713) (lf 1008923970718318670) (lf 4899528713) (lf 4899528713)) (node (lf 15638257863) (lf 140747554947094) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222791) (lf 954870334661230632) (lf 11745222791) (lf 11745222791)) (node (lf 16308936883) (lf 9297969755648862617644) (lf 16308936883) (lf 16308936883)) (node (lf 61028197556295) (lf 1130531059751780372) (lf 61028197556295) (lf 61028197556295)) (node (lf 110620845065368920025317422) (lf 1153029267752779812) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12282159251) (lf 1135012670153392192) (lf 12282159251) (lf 12282159251)) (node (lf 3825655849) (lf 8855355985369596788782) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568553951430) (lf 1130517868967493702) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974903) (lf 1153051260267364422) (lf 974903) (lf 974903))) (node (node (lf 125906229469349) (lf 8855220865286147522584) (lf 125906229469349) (lf 125906229469349)) (node (lf 516151) (lf 963870381587415094) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 8560172030501967134728) (lf 1827031) (lf 1827031)) (lf 3522835))) (node (node (node (lf 4765048839) (lf 3244399) (lf 4765048839) (lf 4765048839)) (node (lf 7315234853) (lf 7084369471799921393704) (lf 7315234853) (lf 7315234853)) (node (lf 114912455614601) (lf 1130481580922486792) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789159081) (lf 1044926379994693664) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 663585) (lf 963864889196724268) (lf 663585) (lf 663585)) (node (lf 134702591025331) (lf 7896107278036934131756) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965261) (lf 138001863180320) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695761) (lf 9076626837863919976486) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677893641) (lf 1080976073842098252) (lf 1677893641) (lf 1677893641)) (node (lf 101717107875993) (lf 7822239241346715402292) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510256153) (lf 1130537662458789992) (lf 6510256153) (lf 6510256153)) (node (lf 974905) (lf 9076861061328427384936) (lf 974905) (lf 974905))) (node (node (lf 100617059377319) (lf 7896026202248525037592) (lf 100617059377319) (lf 100617059377319)) (node (lf 140750441922748) (lf 7822338327135587500096) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 1153055654153191432) (lf 1925349) (lf 1925349)) (lf 3309863))) (node (node (node (lf 110511187370119) (lf 3359103) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449468967) (lf 918826688195428392) (lf 7449468967) (lf 7449468967)) (node (lf 13758980235) (lf 1130484879725854732) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 1107993268392067104) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 83418980840614172431630340) (lf 954870335063883822) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 8855446056262632734764) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150867) (lf 1130534359360454692) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731804368) (lf 8560181064089500958776) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12617678988) (lf 1135030264486920288) (lf 12617678988) (lf 12617678988)) (node (lf 1564861) (lf 7822338320538517733428) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 7674476113383164837896) (lf 1827019) (lf 1827019)) (lf 139104664527037)) (node (node (lf 22542605918217) (lf 8265042148516679974936) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 9298167925027583557696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 9076861010750892507148) (lf 7852597349) (lf 7852597349)) (lf 3350935))))) (node (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 8265060162915189489688) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 963880277192065096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 936826793187606542) (lf 7315693605) (lf 7315693605))) (node (node (lf 756688309476966532) (lf 3506559) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384971407) (lf 9298077839840896450600) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 1130512367516958732) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630956) (lf 1107994367903711264) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14295408787) (lf 1135002774548742190) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 7822230230848925761582) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 1130511269750145062) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 9076734934150581715000) (lf 16443662515) (lf 16443662515))) (node (node (lf 12819030159) (lf 7084306412609045069848) (lf 12819030159) (lf 12819030159)) (node (lf 1564843) (lf 1135006070466002996) (lf 1564843) (lf 1564843)) (node (lf 1126021967398977738) (lf 9076437670186895654920) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 210014640652382))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 101716168335497) (lf 9298167903037351002136) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 8265096220299510841420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 882786895388737556) (lf 7449944167) (lf 7449944167))) (node (node (lf 11610988683) (lf 783718705078321192) (lf 11610988683) (lf 11610988683)) (node (lf 532525) (lf 7527055302971760164908) (lf 532525) (lf 532525)) (node (lf 121509793800333) (lf 1130534357884059662) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 140753863868448) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10256777044238889312262) (lf 918839888039215168) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076626847213796245654) (lf 8855301942174068244526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986667591) (lf 1130538758749208632) (lf 7986667591) (lf 7986667591)) (node (lf 1135041812513980628) (lf 9076861041537218084932) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1466531) (lf 8855211858086892765208) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 9298023804341949300790) (lf 12685058221) (lf 12685058221)) (node (lf 1810637) (lf 6789149491433807593480) (lf 1810637) (lf 1810637)) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 7895990182247599030312) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 8265105231896812109908) (lf 7047028805) (lf 7047028805)) (node (lf 16577781959) (lf 9076897045045469675542) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435940873) (lf 1135014319756378152) (lf 5435940873) (lf 5435940873)) (node (lf 1482805) (lf 9297978762848117375020) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 140754333892628) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 8707800041680603316260) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14429905047) (lf 109964249645128) (lf 14429905047) (lf 14429905047)) (node (lf 3825639465) (lf 7896161322331974303790) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 1130538759688732742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259798) (lf 9003056057440805912656) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 8412526040113757855906) (lf 810731501045317656) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292335) (lf 8265105215404137693238) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474257) (lf 1153030365385375752) (lf 141302345474257) (lf 141302345474257)) (lf 3178785))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125901) (lf 7527136365566029725736) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 1130494775062216712) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110232232) (lf 936849882931986464) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 82814444134824463330082835) (lf 1135001675037114412) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025317) (lf 8265060173910305767468) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353741) (lf 138004682096672) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363565) (lf 1153030367398641702) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84122774184073) (lf 138551552344142) (lf 84122774184073) (lf 84122774184073)) (node (lf 7084382990303170461848) (lf 864790089736650804) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 598041) (lf 1130538762238869612) (lf 598041) (lf 598041)) (node (lf 2072827) (lf 1153056760375722092) (lf 2072827) (lf 2072827))) (node (node (lf 100617059360903) (lf 7527136356769936703512) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 963875879145553984) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 828739301008474124) (lf 1990887) (lf 1990887)) (lf 3244337)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 2751766537) (lf 963853888912998424) (lf 2751766537) (lf 2751766537)) (node (lf 47834058006599) (lf 7896161336625625464904) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 7674584203072756809742) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812294652502150) (lf 774708756306296856) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071952929991475342) (lf 8265096200508301541416) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51132458639373) (lf 1130534357749841932) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057873069) (lf 1098992666072973344) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190661) (lf 1008913530995081268) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 7084369475098456277038) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 1130533259983028262) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 9076861034940148318264) (lf 2007157) (lf 2007157))) (node (node (lf 14899724438) (lf 8855193843688383250456) (lf 14899724438) (lf 14899724438)) (node (lf 2056363) (lf 8265105214304626065460) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 7674521149379438624776) (lf 8389402717) (lf 8389402717)) (lf 1720439936224313406))) (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160357) (lf 7084324435803647606824) (lf 128105521160357) (lf 128105521160357)) (node (lf 4899528773) (lf 8855401037858544992332) (lf 4899528773) (lf 4899528773)) (node (lf 7449927751) (lf 7674737328758622568468) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 900812289282998307) (lf 112711552835717) (lf 112711552835717)) (node (lf 925737) (lf 8855220876281263800364) (lf 925737) (lf 925737)) (node (lf 8117504253868195217548) (lf 137998641659924) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368015970476) (lf 8560036937906308562980) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118207768879251) (lf 954870336271843392) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 7896107279136445759534) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232641372183) (lf 1130517868833275972) (lf 52232641372183) (lf 52232641372183)) (node (lf 9298262528114529304756) (lf 8707800060372300988486) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88255274414894044227608610) (lf 7084333434206809341976) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980091053) (lf 8265042165009354391606) (lf 16980091053) (lf 16980091053)) (node (lf 6510338127) (lf 7305739390291907379208) (lf 6510338127) (lf 6510338127)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3228009) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 6715425583125804515368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416009) (lf 9298167936022699835476) (lf 5436416009) (lf 5436416009)) (node (lf 1908841) (lf 936838887815544864) (lf 1908841) (lf 1908841))) (node (node (lf 106505) (lf 864785697394393132) (lf 106505) (lf 106505)) (node (lf 64324987297813) (lf 7896071249239915102252) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465225) (lf 1130531059885998102) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 1153035864822644772) (lf 1974385) (lf 1974385))) (node (node (lf 31337759301653) (lf 1080973872671359048) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543129) (lf 8265105211006091182126) (lf 4362543129) (lf 4362543129)) (node (lf 6510272585) (lf 1130534362313244752) (lf 6510272585) (lf 6510272585)) (node (lf 135805122822326) (lf 1153051260938453072) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1368103) (lf 8855247886883911794712) (lf 1368103) (lf 1368103)) (node (lf 4362575905) (lf 9298239977124063477814) (lf 4362575905) (lf 4362575905)) (node (lf 140752589668560) (lf 1153035862943596552) (lf 140752589668560) (lf 140752589668560)) (lf 3260709))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674276) (lf 8855301938875533361192) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044945627757707400) (lf 1130517864806744072) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 1098979471933243424) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 864786796906020910) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1008900880974069804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131955422757064) (lf 17181925408) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419363537) (lf 1153055656166457382) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 828746454143238280) (lf 1135023665269669972) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495894168) (lf 8855301945472603127860) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778267) (lf 140754334629998) (lf 778267) (lf 778267)) (lf 1711436585663037532)) (node (node (lf 6715398561535624495238) (lf 8265006119719660945432) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 8265096213702441074752) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 7674584201973245181964) (lf 1925315) (lf 1925315)) (lf 3473717)))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 3825541129) (lf 7896161310237346398232) (lf 3825541129) (lf 3825541129)) (node (lf 98531217821732469624815622) (lf 8265105225299742343240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 9076626824669780443150) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 900827138058944536) (lf 9597722763) (lf 9597722763)) (node (lf 3154485289) (lf 8855401018067335692328) (lf 3154485289) (lf 3154485289)) (node (lf 100344827939109294114947084) (lf 1130485979371716622) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 1099005860212703264) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14295670933) (lf 864791194952532022) (lf 14295670933) (lf 14295670933)) (node (lf 135802102669479) (lf 7896026214343152943150) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 140754334040102) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566517) (lf 7674737355146901635140) (lf 8389566517) (lf 8389566517))) (node (node (lf 6509830169) (lf 6715389545532692463640) (lf 6509830169) (lf 6509830169)) (node (lf 8389140541) (lf 9298167918430513791028) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 747672307484590088) (lf 15101305045) (lf 15101305045)) (lf 141303419248833))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468516) (lf 8264916056523206393896) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874311) (lf 1008922871206674510) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1153055654958497812) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301985295) (lf 918841537642201128) (lf 5301985295) (lf 5301985295)) (node (lf 3691421747) (lf 7822230229749414133804) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806791) (lf 1130511268542185492) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584211023) (lf 1153022670682914852) (lf 7584211023) (lf 7584211023))) (node (node (lf 100615582834823) (lf 1008913531800387648) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558553) (lf 7822338317239982850094) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804653068487) (lf 1130537660042870852) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986896983) (lf 8707908146763358076998) (lf 7986896983) (lf 7986896983))) (node (node (lf 95119098552453) (lf 7822203197156533583896) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 7896125297933001785398) (lf 4362592303) (lf 4362592303)) (node (lf 778319) (lf 1153022668803866632) (lf 778319) (lf 778319)) (lf 3326217))) (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (node (lf 59926403964965) (lf 7822230227550390878248) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147973) (lf 9298240000213807661152) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 1107975676205760544) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 270345) (lf 918828892922937388) (lf 270345) (lf 270345)) (node (lf 93091568025198314593222676) (lf 7527172396562072010796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448841) (lf 137999715434528) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913489) (lf 9076897052742051069988) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825410071) (lf 1008918477656555596) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 9298167915131978907694) (lf 101717107974297) (lf 101717107974297)) (node (lf 712729) (lf 140754334384208) (lf 712729) (lf 712729)) (node (lf 7986913337) (lf 1153055658985029712) (lf 7986913337) (lf 7986913337))) (node (node (lf 88859811084653856798556166) (lf 7527091320773662916632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115624304824) (lf 8855337980866691924032) (lf 106115624304824) (lf 106115624304824)) (node (lf 827427) (lf 9076870015751124008968) (lf 827427) (lf 827427)) (lf 3211559))) (node (node (node (lf 4899151881) (lf 3473789) (lf 4899151881) (lf 4899151881)) (node (lf 1062952877763625100) (lf 7896107275837910876200) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302231115) (lf 1130537656016338952) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 936856480001851424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 95668451000366) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 8265105209906579554348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 1130512369127571492) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314385) (lf 9002893914660080746552) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101165338624136) (lf 1080987066810892384) (lf 101165338624136) (lf 101165338624136)) (node (lf 516147) (lf 7822320306140008218676) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 140754334695542) (lf 1810635) (lf 1810635)) (lf 14020088509751603462204)) (node (node (lf 1384489) (lf 900803493592891416) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 8855401031261475225664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 9076626823570268815372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391803)))) (node (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 89464347826474012186542088) (lf 8265105198911463276568) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127007083520135) (lf 963882476215320652) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547813) (lf 9076870019049658892302) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 1008913529116033048) (lf 13624270987) (lf 13624270987)) (node (lf 532527) (lf 6641611587432091074604) (lf 532527) (lf 532527)) (node (lf 130305886871693) (lf 1130511268139532302) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 140753326932000) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447000599) (lf 1080963977066709046) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 7527136368864564609070) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098995421161226388) (lf 1130531062167699512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664576181) (lf 8707800059272789360708) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 319523) (lf 774702704026288152) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 7822284278442500816950) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 140746615422984) (lf 14832804045) (lf 14832804045)) (lf 1157563658807279808))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962452104) (lf 7379481348182792060968) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259986953) (lf 1080981565829988430) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 7674584207470803320854) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667109314694) (lf 1008898686447255592) (lf 95667109314694) (lf 95667109314694)) (node (lf 12282388627) (lf 7379517379178834346028) (lf 12282388627) (lf 12282388627)) (node (lf 61029271330887) (lf 1130533258775068692) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507192090799) (lf 7674737337554715590692) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14429642899) (lf 1135014321366990912) (lf 14429642899) (lf 14429642899)) (node (lf 3825655833) (lf 954858784151945262) (lf 3825655833) (lf 3825655833)) (node (lf 999917328870719638) (lf 1130531063107223622) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986667575) (lf 9076870049835984470086) (lf 7986667575) (lf 7986667575))) (node (node (lf 99517413499013) (lf 9297942723055982067736) (lf 99517413499013) (lf 99517413499013)) (node (lf 516143) (lf 1008906378532208694) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 1153029265873731592) (lf 1843297) (lf 1843297)) (lf 3195157))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 819747496393097256) (lf 7315234829) (lf 7315234829)) (node (lf 128106595147913) (lf 1130484879457419272) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 1098969576328445984) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10035389081661311385608) (lf 1008900885470511148) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 134702322573461) (lf 8265042159511796252716) (lf 134702322573461) (lf 134702322573461)) (node (lf 7584096337) (lf 138001997414432) (lf 7584096337) (lf 7584096337)) (node (lf 7584194665) (lf 7674728331454972461094) (lf 7584194665) (lf 7584194665))) (node (node (lf 3825410069) (lf 1135019267223158860) (lf 3825410069) (lf 3825410069)) (node (lf 106115288703145) (lf 7896026217641687826484) (lf 106115288703145) (lf 106115288703145)) (node (lf 696393) (lf 1130538761970434152) (lf 696393) (lf 696393)) (node (lf 958569) (lf 9076870070726705397868) (lf 958569) (lf 958569))) (node (node (lf 96218610196615) (lf 8264961083723387158552) (lf 96218610196615) (lf 96218610196615)) (node (lf 140750441922744) (lf 7896125303430559924288) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990885) (lf 1153056753664835592) (lf 1990885) (lf 1990885)) (lf 3326247))) (node (node (node (lf 110512261111943) (lf 3383707) (lf 110512261111943) (lf 110512261111943)) (node (lf 7449468943) (lf 7822338313941447966760) (lf 7449468943) (lf 7449468943)) (node (lf 1053954476615417994) (lf 1130493675819008012) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930637) (lf 140750642249760) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182981059645284720644) (lf 1008901984982138926) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 65424767508519) (lf 9298167914032467279916) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 1130537657895387172) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011597586640) (lf 9076689898154307928120) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14765162636) (lf 1135039058432458864) (lf 14765162636) (lf 14765162636)) (node (lf 1548467) (lf 8265060178308352278580) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 639585916024897544) (lf 2056415) (lf 2056415)) (lf 9445872513900345131196)) (node (node (lf 57727112241189) (lf 9298059816646293913624) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 918844280381472840) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 9076897039547911536652) (lf 7047258181) (lf 7047258181)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p33630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9e1938385065142b601a9082a157184433250a9833e429a826c19f040e075c8268078a14f18b402c81d888430fa4210414f833e038c0a782fd03b204943ed90a590be1f1217bc06b08490bce17b837f05e5428e2dc85c89fab01c47ea50a189c61cc284fc4610c26197a84ed09d16e20e74559509d872e0e4c1ca8abc9c4b05940ae8e249f27068401f81c48e63165c2e4472b8e62177c39546b3802e02a47c946af8d661774357509b8b3613a43c885cca1331c5c38c8bf2a12f425c50984cd1411425e26e84d51401425618f8319046d424e07a8020a1231c0c394508f8e061874394508d86fa422e2dd819083eb0f241e581f49e8f0f1c1904c2189aa137c26e8c209e0b3c147a387631e0506c60ce802b04c206c2782c7650ebe3c12844c3c51efe063c843c0e90235421604b80bea107025c05950818ece1e72385cfb507221c2c162474f8aa228823a5c74b0bce1d3a83fc2ab134941f62a889a29f473e8c2c3506b820e41aa83dc1a30c9207d27f2c3c31fc941e62dd859d0b9141de1d6826ea0eb2c94839c2a117f5227644e8199032e225244ec935032a2272838c3a10ba30f141ee45cf8ba215cc2e747fb91120dec40487faa0df0c2444187f390d21fca836c3e70c3a102c2d18517030141ae2d18180a0d3176c36250678e921d1c18f853ea0cb0c6429f50638b761722830c1a5048e008282fc6390d85417617f81d8a0b70f0c1eb5059802617da82bc637082b0f9420a50558c861b0a829c3e500ba105a828c2b90721413e0d186450bed413636587b0a073191481c47cb8f96412e43687b28fcf219c3f350498ca2075c823c6cb10951f8e43587e2902f205c43587b09b57081410d8daaa08b1d4c6a9504388a210dc6365041848a0a2a81fcd250592330a81ec715198540ee01d8408a0731b9c36150378bee1da43848586a06b0cfc1a78b9a87f30f8c1fc441187ca1042819c7c91cbb21ac40b4e51a06639740fc8e50a06708441028e4aa06306740d8502f80c20222816c28b0d8d40a61cd87709f0b338406d8c6285bb1b9c30b87790d561aa43cd87990742166481485c904ce15fc3648fc51f0a3eec39482dd072140ae1f185ff08860fe2814c79b07421b247e28f851f76091439482e704d937866f080d50182381a6f0cde1019a37a27c7c3c91f1d409e2cf83ff095d4096390871d0bed408e1ce86850ee9126642188451009125624a856b093140862b981908f0716943c147a98ece1e043c187030c2e17da1f0c1a10072187c173822d03950f7e1f0837d07bd02460488005011d1e9e02284048007000c3d487a6a03f026c24d80b2a03b14d42c3442980de10a280dc5c30f1a40667c0883c88530fa429d86470851405e0d18315045207ca80ac6010361404e31f81f2a023191c38183190e99403e1608390a01b0ae4191500b808a046a7a4cf491e061d647834f498eca1d747a4500981d20522803c3e70342011c010500589fa161a801c4571ff5216e435885aa00318840238406902720ec4094fff90da1f2a7fec45b1ff718f47fa4ff981d60e427fbc0e90fa7010c175811a8f571eac3e9442387d2108a7fac3e908493fc6321864b05193e261f48ff0905f3e244174ff38cde1b0a7f8c64b08493fbe0d181f49fdb138c2e44feb8b3a3dca7f4c3ad1ed93f9e08a810700413f9612282909edb168c7b64fe38b3e146a7f0c3e908513f7e7e985c29fbb0e941ee482b90fe20aa3e0c85f0f81215e43388569fb71c0c3934fd98ece1e0a7ebc86d10193f5632581f28f5b1eb44174fd390e220fa7e8c5a71f9f0e8c0c14fcd902620ec3e84fcb87423ec27bac5a71ee92f5e2d48bd69f832034436884c97af0ec40c14807853e2f5a3f4c71707361dca3d2c7a509ce138c2cc88070f2a1fa260dc3a307ad21f633786aa8fd30e8c1eb832d10fa306c7bf835905563dd40c08fc1156a2b6455f80f70e2e0e6c2db83bd0e7a0adc3f4487d87460f5c1968f7515c20a8c53c8f7f06b221f260dc2af05563dd451847058ed21c142c3487d9816306c5bd8bb10b6e060438b839b077a1cf415b80f70fd31e2c169887d10fe1fa27e4c24505193f1e38b86698e7a3a92333c6670bb619a27e2c5e70bda1b0a7e1c5db0bba1b0a7e0c2ab15c53e1e2db8f869f7f19043a44fbd9f0221ba7ddc3a107ad3ee61b283d69f5b0d847be480789ce138c2cc8fad100d0a56195838b05293eb67ba8fac9f6f02b40c14fb5834a069c1c84fb39f5e0f4a7d8c24504e53ebe7bb878c9f5b0ac41538ae09f571d9c1d786a70f093e461da8f909f533e641e94fa7836a0e9c1364fa5817a06427d1c0f1031d3e8640087eb90e61faa7cfc3eb07da161a7cec2b91f3709141d383909f3321c44004f9787523e5608581809f27060c0bf83a902353e4615b83089f1f04cc0c74f8d8c22197a7c5c61d081121263e486cb90d61f52364c6c90bca1b2a403cbd71eea0aac56447a589c6139c1e287a517ae0f2c14f8b328f5f1ebc40347a589c60f1415883cb05422c722ecc7a5109217627c4c86511093e1e35b878c9f0b0f0c3cd4f8381d20082438c87310e13e0643f887c9eff0d7c7bec39f07ad3dee1d3826e9ef31764425886b10913dde43e887f0ffd3dd60588f73875a060a7b8c5af0b853dbe2f685dd076216a40c08f6d0f0a042c3964f6d821a06027b5c47b0959) (ReplayFast.packedGroup 6 0x3f82707c5ff0c4e1b643284def8c9243aa6d1c08f0d9e1b7c36c90f91d8d24c6324874690db19c42c3486b8dbe1942433d04b00f1218e0718151024914de0b690c08a6714dc299485f87d201bc29d842690ab167c28e44258c7a053e1f48424811f053c762863d011e10ac1f48855084b019421248559b46053c767814f011e10ac7fd8ec4829f053c42a8e0f1b45215675f843d011d1f164368854829f3afc047842b1d8a053c21e842f2162368c75d8ead046600ec87a819f00ba18dc04686390c76052c0b5816d1d923b3471f8e2d0a4e038c18281250f8a217c3ed827d03b52176433885c8813097c3028491220d053e75f8ec5011e10bc75d861308560f9c21e8da300761024759903b1d663b14877886b011e10ac2178ebb087a368c01d8089011e10ac762842f1d76184c32f86cf1d6642c4756843d1b460f9c01d8409080e053c71f82010b3e393c1e880d31bde440476390db012e18dc02e819f04fa19b40eb87df0ffa218c35e840f026a04ac0c083a3126200820a7c2010c6e0174294814f1c5a40ee28b903aa18300dc04650b1811e3b1421e842f1b46443c75d47f590fe1fd41bd50138856022a767c06b218d023e04787ef1c1f017c435ce0f0192393a07ec0e302a2142c01880fc901b067c10190d88fdf43046d147e18796062a3eac60f0cde1b9435647c78c5e130420a421f878a062a093c2fd21bd023e76290c11b46148c04740e5806e0222047d0c11b463b14047823303363b148608da3011e08cc0a5816b024e022c23280e4824f43046d18ec5011e05ac0a5803b01cb039475d408f9d7e049c047819b8fde021a047ceb3011e38fc1f281f704563ab40cf805d0c6e1fbc04484650cae197407d8ecd043e066c20b881f10761f7486f81d705f209f486a8ec8833703a4756805d0a4a052417c90df0faa21ac3e38e4f02c60f442a8819a843f3acc75681f701f63b3475d863700ba0f947168031043e105c40c881f10da20ec40687dd2172437c76582f90e9b1c0c3a4421f9c5a3acc0af8ead01f63b3402e85250aa21d8c7658e4f0e060f443a682f921be1f5443587c70335023e1f2805b0fc2023c043821f08ca00dc75d8e2d02ae14a486b41279d7e404c2328085024e059c7598ebb1c5a444c756863700ba142c0188ecf0a4e42c431d8ecc9d9f0f9420b881910da203476783faa1633acc8898ead0a4e3b3429287631d961c0c100874d05f242c2093ceb31d7e404c0428e3f043e14a402d814b07ca049c75686372229049e7598e3f1d7e18fc093821f85f20bf410f50d7a21a3b3e2fc8ecea027393c809808b006a034c6f75013a02638fc75981f704563ab407d8ecd0c7642c417c90d70e0604d43a650d7a0763aca858c0fb1d9a017486f87df0ffa20843b18ecb02661c0c86b50139d661f8404587ef806a37bc0698e4e8fc3016c1f281f704563ab40cf863705fa43f40ec47bf8a52105a291c3e90c7a117c212451f83463f5216ac1670119087e75681a3202507ce28f85750a4503ee02e910881cb3b148608da304663afc1f28e3f00b614a40728637082e206443687bf01f6021c0118037043e38b207dc52907ca016c20b881910da1efc0b68e2d01c600c407d40e59d7e38fc294805b1d8a43046d1823307ca3ab407281a30c7e07cc0b682f9062e38b476680e32161087e07180fb8a1603ea072cebf1c7e14a402d8ec52182368c119832d07ca3ab40d1863f03e60be418b8ecd0a8642bc4c5881d043e1d5442f87e11d961f1443281250fde039407182d51c5a0ba44e5511f8b7a44761e28190a2330f9c2044ecf8c0a3b1c3ae8ecf1d9a1bc488c511b8b4605fa88cc63b0cc1444e0d1863f222607ca88bc3a302f9445620b881f10761f7410090dea1df18ec8775113863e43ba093c52900b60f943b18ecb1d9e184433086eb1d9218bc20b881d10be1f1409347e38fc61f52888c3c106420dfc1eb510f8c7e08ac87ac46521e94436018850b01c60fec09287c3901621ac3e145d78bae174c885c2fd03b144061f3804122010b8e17182db0721442686890c920bb067c82e51078cda1a22882c279017d440e1f28305215e437c864d0c9103d44062548406894f129c24e85868a6714cc2c350ff8c6e0f9417c831921be38fc87ec7df0a521ff44108416a1f7014486850f99fe63b2287bc1a303e5115e31e845721eb184c33250f3903e1af441d8860a1e3067c027905d8c6a4172877c75d1d9943b613e86bca1d70c5c0f950e987c600a41fd500982d24022873c6e521cb18e436350bba1761aa2871c24d0721412e825880c8ef700a485c45158a2a1dec39350e18e061d1a86fc19f0c6e076280bc63f202d43768678416a1b73b243758ecea1b309ec0eb50d787ca1d347df85251d9218bc20b50d58c6e067c1f28fbf0e9617b429286c5082e09e4869c81f2192075a868c3e50c66149c20b50cf8a4a1d2a866cfd71031432e174811aa19320ec3ee50c79c1e030c72750c58c821d442f686cca187397442550c181ae393a85fc27d03ad42f635590bb8bda1c9a85cc3e30c1214241fd503b8ec63b2a2a2c3e908b240ea2a1c5430af615127c4c0711f1142de27e8540a16b1c0c30e85f6a167142c1fd50b1a15e42c40924f8b87ce3e2a854c3052151048e1f28417024642c6852881ca15f18cc29884168f6b01e4194c83b0f69)) (q (ReplayFast.packedGroup 6 0x3cec07085290249440e31c9102a20b44140e95193845a08c48bb51918c1a40c47e683faa2e31104223842f1e9a45c47ae515d843208448ae518f81a63a728c6c0c91d39462e7ae8ee9231318fc30a9187a1ee07c40e58f9d0391461631081caa30708cc78751818076118c045517f8c4207228bec06102d6021a104c45908ba08228bdc2771bf945e68848f5ea2ef457c7ae517580ca117c045517380ca148a8b8cffd1e7545be01d8465011545b63b28f5ca2d70cb419382fd14c145a608583a922cf169c0c0516580661804328884d1fae3ffc1fc903109020944856516388ba1b8c7a651618c5a458404391630dc6419a8b1c84d10963f5c36588091c6605b40b38f0f2182390a8b0c0351bfa1b8c85a42099e9a3c9c10490471c39457e3b28f0ea1fb00cc1fd81b30a0e43f2823c62d208d08260ff820922bb3b4c78783e10ebe3d8a8adc62d0416075a25ac04f041640ea258c4b10aee12d2896c6cb22ae3b3400b912ca2b318dc02e827d096e400289bc031226d455e31b805d22ab1b2c8a9d10503ad454635086faa29f0a248a6c6451fdd3f561448fd4a16b42d482447bf80b61efa8a5c35b07ad4526381877d0e5119ce1c882670ce6450a8a3c2b905d9451612685f68a2f145c20551438132093a8a0c201024d1d3e2b2874ea27f146408d513d8c72183c3728660a277141c01883faa273121c81551378a160fda89acf9d06dd44ce1888148a183016486051318c863f82897c5970a353eae02a8faaa08f429c3719046a25b0be40a45049805a4122895c60907f544a60ec90c9082d449e08f8416a24b09ec0eb51238c761992890c3a3030144561e4818aa0af0bf482b5113857603d2886c5730301440e375865e9d6b08ac031808a9d5f18ec8704eab9d5e3ad41028eaaa1f7169c0bf50cda19a105a877c5bb03193e2e28b8f8aa1bf019421150db80ca3eda865c47d014142fe67b8586852b0f1c14a50bd87160caa85acfc120cd411e8239066a163419c2ff8031109a3f5c1fd49fb8aa215944fd50af8c561052853c05504f618b40eb50678bfe194282bcec9209b43247665049891240aa800d0011d913b4637186e11da1405e1e18c1a9f573eac31b827b200140563cb83dea02316740bf5001904243d40eb4eaf843208047574fd58c8a07c275cc441086a3ae2213c64b084d3ede31e84269f4b05448864f918c92419a7b7c05f1fe9048e02d812290ff013c82648738c5a4122434c5fb21dd0a0e317828285bb19bc16e48658ed63dba13bc3e704ed102636a8408901b013c40645d780b2175a422c3e72169210e02e910290770f94857412780ba049a41cc19d202920de2d38fb6835f06740d741ad833a06b20d9c19d03650fd61f183f487ef0f8c1fb43fd87c60ff241ac32f1f21076e0cf81da83a7067c0e9441787ca105a0ebc19f03ad07560cf81d490670f2c7d2441387ca104a20cc3e508312026223911281cf202407347f7908a1fda414c84510851ff642288288f6f1ff43db481f9076207a04ac8650129209e43288268f7721943dd47ed90d21fb23dec8730f791ee643987b8904b21cc41247f190fe1fc22b8c8390ae11fe641a85708fef20dc2b847bd906615c21bdc7f906f51ee63fb837a81cf1ef407340958f7202527ddc7790c2e42f27d5c63700ba12e420a47c780ae1f1a766c05d21bd3b2e21e90fa85ef0fa417b41f5834607d20d8c60703613b2602e90568f071d9c3c147a787ce1e9a75fc3c31f751c363b4870c849f069412741f1834607c223fc3eb08fd07360d081cc839706840e541c78342071a0e4c1a1039107be0d181ee880b0f9c202440b87ce102a33bc76b0ced1e063b387808eff1d9c3bf442787d2109a162c1a7058907160d081c48f0b1d9c3c2440787ce101a201c3e70805217e323885e9d7701b480b4ead87ce40023f7c5a51f5509de251840683370e2c1c38322811f1fbc13b8061011e3aec0cd408f811e3afc86d805d1d5a1fbc1138fd49d7709dc3f7816b1fa93ace09580209c7f1b3c3614853844e3b12047c277011e1d943ac875f1d663b34765853b20211d3607490ca84ef1d347ea427184e20e0413b474d8fde1d3487c90be8fbf11647fa474d9c7e3ab402c90db011e18b40cf87ef216210ac22c8ebb0bfe1d341029049214e3b243ef86430ffa214a3a6ce3f1d5a016486d82f9060a3b34323874ca167111c85950b180b2436c3f780651fea023c32390b0a22700c48595049840a4122885c0652213190c7fa51018cde1aa287fc61922013e761e38f9ca1fb0b1c08d50db9d7e1fbc047843b0eca1d643af8eb31d9a3b2c87c87031d5a436c10290fea1f3018c1138deea1eb1ff43ef50ef843221aa860c209218143ae17c8525029143761878390a1b7023c7df8ec9033e18ac1f2820504fa075c3ef87fd1042437286cc5f50bd61d1a6d1c6410e8d214e4298da2a093067c13e86d92091435e8238650a03716c480d50d5810e434e00380bea18f430c3284da39b461942359c5a70d6537be0d18deea1670f8c2ff90b28f7f0f943df43fb87c60fea0ecc19f03b143060cf862d22150a0e0cf87c70506434a85fd0b1011d1d36047875f0e9a3b2a7eacfd5011d3b160d18ec4a1631d64766503b804a057403c4fd58eca3aca767c19f217d3b1e0d183171fa93b1618a8fd49c9f026c2c34e2d80d6) (ReplayFast.packedGroup 6 0x46fe08b8180a37b3ef43b951bb8ff61e3a8dcc0f7030146de1e183dca36b167489051b38e861e2a8d8c5b7235f0ef439e878aa35b16e42e551ab86ca0f7a0a7c647029d1ff63fe8878a35309b412486a8a34f0f041a98f7c838b010c0e251a583ba0a2a8d1c3590ccd436e2ce8fce902f16740c1447980de108a1bdc3c106b60f6a181c04f087a18dc03c8817082d0c063068f0e84b300e40e44253841a3c3a0cec12108be04ec046412188be436a04ac19d07ca1ecc3d88fff0d9639748188ecd082a105c12c825306060c04090837b000611e404a4f8380ce3e0a8d0c63703ad467e07582c4a29f01a48a7519d851202fa884c06b2211466e376866290cf00a40b28867217142ce012903b209642ca895c50f225544a629282f922511fe63d687f89fab01a47ea5199804a112470e5197807e07227aec6211eb9427e376909ea2c7010c8b150fd8c1a43f28cac7070589464e3108047230d4646021861f05d6072a8c7c041080946363008f0ea3171884023840aa31300a403c45dd8bda177439651198c02189c36c829b1e1d3b161108ec49ebb011c88c4e9d88aa09da6e9c6270dae12dc7ae40e381c6374c06b8e9ca30718341fc903109020944841517b8c26118413b5179808e45b27c5c0451f1509de0208276a2ef125c41387f8a2e3182c787516d844a4622767c6311d9d458e117861522c30b940e55155859645528afc06f1ff5457630683f8a1a718f486951558c1606ca8a9c47b0ced441615c8324a1d7185433250d388b60bda863c64b03e13d9e86980889ec71b8c21b86509ebf18e4376865e9ebb431c20a4f4d87f23f043284f3b80be025c8ab4f278446022a787c02b04b640c2774c031059206ca769d1550f91390e02c82fd03b138ce30f81ca9bfb0e9c7d84d67825e03d2429c06102d602323edc2310072018c8c447cf8c2a07223d5c3c31efd1d36172817c85373ffc4268650824b192c3ef41238066183470e82c901ff20543d581b281c7038c0918f3b024a214c76980ff004600ec01b80351e4e38cc6fe842f0a16096c8c840ff81c6048c79d885305363d7403080ff085610d421780891e9a3c9c0b38613223209dc88d40ff81c6048c79d885305363d74769812500c21d342fc860d0c163c9c7b184651c863e2c04491191c66052c283802f0fb606b43e787c101fd1f6e74e825b1bfa09dc3ed474d85363d74769812500c2359c8828f0f1e4e03a40198e331c3a20543d581b30e9a0b248c180869acf0a6c7ae8ed3024a0b1c6b3816702d638cc179802f0c2206cc3e487d10d96204c7b38e1d1e4e119488791031dd23d7c83bc05d0c6e3b3a70ec50b07f5359e0928061010e0224115846708ca3ba47a68f2700ba18dc7d580331c3a06cc6b387c89e1f049403090770fae20648828f2700663c3c40a87ab03661d34043822b1dd2017431b8ecd21d6105a3a6c16702d61d32882c4650c263a7406e80d322f63d3283bc12500c23f5c7ff8f0f1e4e119472180890366059c0178e329e1f00cc1fd85070a1638cc0b3811a9c870184232916f011208cc0b3874d9e1e0b24719429b9da61d3414d915e8e9b008c01d8037006a3c9c7198dfd0a16096c104429b82d6180421d862b024a01848be8089044e3ba402e875f1ec60a6c79384631e9a1b8c7d58e430ca10a6e14d85070a161d34719429b8066180410483fb10163f5c365884d03ae0a6c328485381c600e44298f5d0eca3c3c116917c9c8738744258d679cba44b4292841690a700e407180610462022c23390768fb703747a6412580c2359c0fb81251da600e48be8f0f043208048c54125842207e41068f5d1dd23aec787412381c601840918023007600e401b80351e4e3b4c7198dfd0a16096c092825b0fb60826108844723210496215845f232208447ae412381c601840918e1d024a07dc045917d08be3c3c10c8f5c824b0fa403082091dd20494215845908be11747938f5d1e9a17fc31686e30ca242d44268dfd1fae025c8b288091da638cc0d08f828fb73fec7ae420980c2192c7fa88531e1e117c8b6412381c602d4092845f1eba048c774885322bd0496030808902d63c3c8b680611ff5048e215820881c7038c8c68e1c81c7463c6fe80351c86017c092808b010e10ac0a587db1dd201648828f3b0a5218dc20b882121ea4504787816d1c66038c09151058856017c22c845f08ba3c9c7ae8f4d040a45823edc05f231e37f401a812501161f6c79d845d20ef3d3406e8e9c8fb7017c0928fd51ebe463c6fe8035011610ac04b8e431ace103402d85290c5e105c2a18819103e3f5c42887db1eba11948c4863f1e4e3b4c0f8860d00660fe4142848120ee02ca3edcf5f00be193c36c915d152e419c37d91811e4d04968c78dfd1c8604943ed8ee9044e08ac8bb47db8856464c76981f70fb63cec22c845f1e4e3d748b1862d22c91f6e02c81f7012e017c2948637082e208487a9152824b390c8c78dfd23263b4c02f80350112052c0928f0f044e08cc0b68ee91eba38cc02c862d0c02038c3ed8f3b087614a409147db8fb621cc8bc47dba2e211347938f4d04ee176c17b412580be00d4044814b03ee025c72187650ec63d747b18f6704561844774805905fa44143ed87dd214a207c8818f5f0c62049432f86f71e9a46547fa8f3aa32b14a421a8416824b17a42f5863d0042))) (q (q (ReplayFast.packedGroup 6 0x133490453118492454a987c775261b0ed47d4530b8f5e0f4a984c3ad016209ca983c3ad01623ec2982c3c907214c0e1d491bea6030e9c0da92d905e94bfe1d381170162061290dc67f24354bf612591a4a5f745fc0e4803908e54be61d48180a59f021496752f7874e070497ac24504dd4b0e35f86c10bed0c36218830ca55318dc96152a58c5a4a92940c04f250149fe21e927ea167111c8594209806608226e9c4371ba53d8e3158f62a16b110c85a50478886411a359c0070d6507d603881f4a4cb014495451e5899249928f0c3a923c944ce1d391e0896b114c25a51198422446270ec0311c394496077913293f7158c4fd417980aa4492073c17901cd46ce1de91b2a5970194965515d80664572959c6412565468602e91a0838f187c0e3477b88921dea895c03122551dde1ce8776a37f168c8df50a7840a429a41dc05b10754bce1e2908aa5e3130436a862f04fe19b435e52cd87463db2866c61b21990b7e16f92cc8a2f187428b517f808e45fa90ec3a52439491e2d49246884f01c421352ef878a4952976c5bb0b954bae75690ff04d94ba60c1925101654b9e0c08183012e3f9a972c11503094b8e0ee8f46a36716d48d951f1875a47c2970d2df0bee1da415e8f9aa5bf07843608fc8a5bb042c1b182f305da1c1c15d85f70d82475a7eec7931fb917362dd87970b99406680c878aa34b0f1c8d2457188ee16442b852db82660f2419052d987160dfc0da826ea3af0a34148809723ad4b5e1cb91c0a5ab01a483d52d38b4e060a968c6a70f054b3e0da823ea19b00fc13481cc861b00a42ff862b061a01e43d987b11fae39741fd854b25150c3631580290bfe15842ab90cd07f50c2e1868377061507d63258fe10b7a07d40c752cd81d646528adc04f22b54b2e22e92a6a1fb3f5c7ff90fc8a2f011428b52c988ca1092963c0330c1a0fea962c06101d2059c0a452c38f7e432472152c18ace15942ab8c16a177185c85d52bf858e1caa86bd0d703ad4af62ff844710e53f363068fcc81ff183401980fea00301748004fcd80663f32141c05d050503fe89582cf01fd4aee019860d2061416600a90589f9b0fe47e690308f6b3ba40ad87b50fa1400631b9000a5731aa405786aa9dd3183477452b789024ad62ff83f8901b18dc40652b38cde1b9c36252b188aa4aba363c66f0c861ba43634fdf9fbe1dd2957c4a11d594aae01f92aaa533183c94c4173827605ca956c167010d4aae30d826903912cfe2878b3ea097412c81d52a988661052953c03501154a962fd820b0ca1431e03890c6a54709ec51552a18dda1b2294ec1550a520c0a180c0330c1a4a7418052838c3200ec2319282a53f119c333529d9f9a0fe214dd18d0c020a6a94dc25b011d4a663788660a52f116488452958cde439a949c26d0d5d4a4631f82290cc149ae021926aa51f0c5411f528d80ba21ca8c6c21123193fce3218ff2a517014420b52898cde413a943c3170e914a160df826ca5071284203527f80a2084c93f5281840e49fe0b28078a4fb0bfc527527b90b2204c1fc47e59ffe1f9293cc81f10c149de31f81f0a4eb084414d8838a327192c0389192838f0b9c0e3468d8d1a1a642fb52738c32185c28c5271834a068c145526f8b46027c04b85870706060a928cbd7007a48da0a2c13f028a00827b5c4e50d3a169427e83ff24a214647b59024a4db13f428d526b85d648e2934c24b0521499e1f383eb095949962c69208a4c71a5c34585f6a4c31c7c39185f6a4bf0f242de8147031d49762f385db0e59496e239846b0c7a3f8292cc3c90266062a92bc5bd026a063292ac5bd026a063a929c3c90286062a928c653083611a2927c0ad030949361e287a0a4973c746e484331e59492621684451b5d491e1d88780a41b16a490652378b5248da922c10b05e548e630f81cc852716a491c428f85260e1c1475243821a446a911c3a9244549060ee8326a47f043428d523d83ba066e0cd828ca47716747cb5239821648de1d88180a46b1e6c2e54c158e2e1c6460a521d8b364872919c58f0fd148c628180f4a45f0f0c7dc522d874a3f62915c3a50f2a0f72914c3651835489e1d1914aa44b01a40f742d7873206ac1a382d6a447042c0be52218c36072290fc3c31f5948763ca8fd8a43716543ba47fb8e7a0adc3fd878aa433077c0f3836ca42f0e7c1ed52158782306a8d6c5972359484e0ee828ca4231e4c1ef520f8c3e186c3c247778d0a16543bb520d87623f62811c5952045407e34b901f2395482e1d88f6ca41311dc24b520783ce3d1a902c69b0d1e17da901c3b923d716d48f5520187721e2a8a5c3c1229547fe1e083dca3fb0d641eb51fb9f0247e62d891aea3ab0ebc8ea51f7857221e60da82ec8fef1fdc43c51f583c60c828f9c2b70e36479a8f8c59d1fd6060401e80a7020200828f7c2b723cf0e6c8f351d58b3647528f6c2bf09fe03d28eac79123a947ae39d878aa3d309b430d81caa3cf0b4c3f688750ee5479608582f0a3c706d48f0877904dd47860da82eea3bf0e848db51dd89fa14fa8edc73b0e7a2eb28ecc4770989475e0348020a3ab1a7c7ec51d38b261fa28e8c5bb1f1d46ee3a182b72375473e2db8477105d473633c8496a3971c1439651c98d761e328e3c88110e21fa28e2ca8b0d76292a417c78d105e13128e1c4fd0a3147062c987150ee5) (ReplayFast.packedGroup 6 0x39b4372865d00be4e4c9e0c03501114efe1d383d7164a4cdc0da8235010a2f5492a855517e94cde1d383d7266d4bfe8e0921b17de2f842d192fea77b070430882ee842b34ac6b082151a054eee03a833b1b314ee631d8748a76f017c8424e4ba76e084c1038e4aa76f365c0fd8d94a74b01d463d53578d76310a86ac18b00be43529a0c3a7037e044c1764fe580c2052271ec73d174639cc7318ea9067e0bf43a589ef026a38f24bdc33f13dd0c2e08b8bfd26ae0d7c54e830b07864eda185d3b9048a045c5fe935706c20d7c1a98bcd153a289c196897d12f60e9c1578c57057a0a347f28c45077a1cf42db81cf0a3e4d043c588830fe60c2c9d28307023a314c15a85bd0722160c2a353b9822e2ff49ab835f27714e2e1d383912716043c83052b9837e09bc95c826ca6af4d5c08b8bfd1d7e4ee654e93b7853a2d5a9dac00902914ec60f4828ca73b0f141eb538380c643da15ed2f70d7e1b0415e92c283df07bc912938180da062a15ec76905794dce7d380a727014d5e08b8bfd078a3dfa970d2f70d1e4b82980c23f046e47d6031907aa29b018c8a64117879a4e0c08b82b118ad0de60a191f4822f4c041228397074e0ee408b832d07a61ffc4008f8110e20de40da835504de4e5c33c93b086f3045c980808106de4e747ce411787724c041cb938301024dcc08b887b0f5e0f4c158834f1449045e0da8245074e0de408b9356a6e74e0c3cf808126e54ece96b8c4ca72f0e9c9a980b105ca09b29c1c3a7260209149c1897b12fa4bdc9cb81b504de1a3c1e592e0a7530f2c7cd52f78d364bda9cbd39727074c0412283a7270606d413786791f4e02c49d4839701024de41dc83d30ffe20047c0887127631dd42b485950f161cf45dc538381020ab49b883b9072e4e0c1e9535784da09bc058867926ae1dd29d6c0ab04d94c06980829f16ad4db608e818ea6030ee41cb8081260221ec3d7829f26da0f4a980c3b926520e5c04093ad26f20f4c3ff8f81053e2c648d792d70ad22d2408b9300a75f3e9c1c582eca75b0d541d381b505720bb408b91330e1e1dcc3b885950b2619e461393ab81624e4a980c7750ee619e43879300a633168c98c5383900221c49819382a7530f1c12283a7036a0d540ee826f1f921b9411b53a7876a0cdc1e953a5823e1d0c185434ba74a0d2c19b8a62a74b277c19a898ca7470aec07482eca7430e5c3b9539f8f3a39ca9ced08119dd0206085923701014e6e173826ea3ef1ae43648ea285030a043c44081810247dc9ccc2a715fd47de04091f706c64e5e1568a9ca3ef02043ce83a9021639cc1a68339153a47dc5e6539583c20a329c9c1b504e14e466109323268b133462151e183760bb23c1c69d0f050206040832d0eda1e741ab9391268a0d8c15688c123c14e46040832d06ae4d141cb83b907a61ffc40088711f020ee49c88b19177e47262db91c8a7233e0496b91af0b6e3fa461b51e1874e0f2c9c78cef1f694086020851a9f2b017c0338170892b4c2c4444081a3c212549a6810b1f2a02040bb4f9587520f2c8b492231f2a420c81052dd827210742a15245834e4d628f0c49523c20ac44bb8979271d47861d38495055a042c92282b9078e3e748f082ed0ed21dac30f81a1036a23042fb92c303d23f22922c10b048a0e9c1cb9391036a3e9c1bc924504de0bb4055886f0c2e1a3c0d383851f024b7448e91b324aa25ca9c8c8bf11824e3e1d383cb24463e5405380ab0ae615e441993650041125624a9368a59f1dac1248390892b12549a44eb382623aca24ac3a7072e042c8b48fe92446028c14f8b3b16924ca40da92cf06f20bb4598887725b2135c1f888270cf212529c6c05f01150de61d381b506f14d4e0589352a7170e9c1c882ed037e41829c4c43f1e050de617682f325b21c3c33c877085030de41408306a70f21c43ba536585763e6a989c0bd26c91ff681187fd26254e16089924ea68b4d147cb5383a5ae2a3a8a8c4e522a14e060558020a68b168c9a2537f8322025c997537d8e4e0bc29bdc105022600829add2f726b54b3e32e92cea6f30d3c19c89dea6ef0d3419c8a62a6eb0ffc25853739ce64dc61a6834f13194c4e2ca868526254dbe0a2818ea6db0d3c4dd536b88fa4cba9b4c29f05622d529b3c38b070245129b2c0bb00414d8e08180209f47063c7d18148a6c3237c47085f6a6bf2b0c19b89a4a6bb25dc4bc85f6a6b709141d38fc9052237f413781a3012e01a40da81bf230e3e6c2f493598576008215ec3a71f363ed415e85f6a6af16542c98c26a6ab165434280a5204621dc413920917d14d4e2d38184a6a3077c05e828ea37f169c1d491bf106e060441986b3269f0414010534d855a0a9c51b534b851a4cfc148533d83024cf40c142f582160bd28a2cfb5228a0e429a4c29f268f0a9c5565345854e0e5c5618af3076a3ea496b534380d611ba9a0c0691bdd4cfe03490f6a67b00f4059533b8306060401e9082a6732c9499bc29d14d94cd604b8fa6a6670af41c8531d874e4c72998c247017d4cbe0c7819100ce02fa996c04108154cae00b8148a6530ab414f8a48a64f169c74984a503051c2638485f6a64b12942785323816230ca990c3ff0959093e04e824ea63f0ac41538afca63b09bc98dc2d907214c6608b8184a62f0ab41588a9aa5cf168c9735315869e39ca989c0a52413)) (q (ReplayFast.packedGroup 6 0x368492341c1822e092408b83a7057a06d40f292f50ef21a9c349869f0ece3e74391871f038213d404093791ce513d649b893517c22fec5d185f709ba078411b873d0cae18ec27a8f5883cb07949b48d9e9c0b0d3c44f4da183821e826cfc1e5038241d20f2c1171b3e0794392829f137615845a441e5822e0794124c2e9246d079608b869f038224d449b83a7057a06d497a811704de0e1c124914d1c0a07949304d8d8f423f6215ecd8d057a36840e081170ece44d2731c5a9246e0ba43c24e3d8ca61bea1bac5b7105d0d2e1a5837514d9368608b87671b1a3e746c68da1057a38f40e081170ece398c98b82ad0d3e4a149ad4e6394da27bc9dd8ba29c7b091483d805f00c60a2a15ec1c1010224d449b81171b1a1d9c6d08e3d0d3e0af49ad4e3d94da0abc5fd4da1879636326cfc293022d04de09b92069b1b070419d477fa6e229b41a889ee86774ca499c42d984d206120e0c3a7022e07041af83d706be0e9c1c2838723c60f7a0e0c1170ece0cec0e083c31f360b6c91b41c1822e070452482d90f2647d216cc3a70ba107063bf81c084cb0e9c16c82648eff1dfc7ee81168eff0cec08b838707aa1dfc34f81c08eff0e9c9cd877e8e9b0e9c0df93ac8d1f17a42f786c286eb0cf41a889de86770e9c9ce430b8f26085634f920c83830a7486a411783820f2c08b41e38afa029c05041178382045c0f1821506160c4c5d19339044e1e7439e8d9f1d52031496a8e0c8617045c0f18b2520e60e9c0e08385061606d417683871f4e00f41378215022e078c5928935126e1a3c08280a7004201a4031823f17d2439c05b86bb1c110c2e08b81e32671085608b81e3164a0c2c10a829d14da0d543ce8ba30e7a3aa4731930304fa2fbc75187151f7e1c0c7534215822e078c0e083c917461e7471e41e3878a07060e092b9022e1d340f18245042a0d5c1aa81e713de41ec536879d274a3e7210ac1c12572045c3a68935126e078c12282150c8a363415e86c2842b1d3408b81e3048a0a445d183bd038224d449b8f8517f64b849c7836e83831d3408b92b9126a24dc0f1833b057207a40ee8f9d277a29b484081c1266a085219dc74d022e4ae449a893703c609145d1837525c20af49a5829103d618fc19d8937126a4e3a19dca6d126a24dc12289ef20f601d419d93371b664d941088da126250dd63a6811717460ef495c81cf126a24dc0f1824506162fec7c282910d6a1cf43c48881110621c43f9938f25fe27bc1ba833f060d3e163a681e3022e2fa435b84d51f094ae60f182451f924e4408b874d126a24dc15e8d8d17d22fec26a8937126a3f2415e824505161ad43618f850c824ae41de931317460aec09e832aa723045c3a68937126a078c7e482bd17f609141458be909aa1ad47e18f85077a2e8c15c83230c824ef27c2cbe90b6e02d449a8937074e20bc23b8be126a6044c08293129bc31adc7514d8d8ed64f2a3a6cd8d1f0a068c0f18245074e4f246f085e90c8a4f3c8eb874d04d937866c681e3048a4e5c1a9835f1f0a068c99f90f72696005403182bd09e237849c88d9b018a381a9e7c10526ca4f362bc92f8a79719bc98e507b874e4e0483d52e1848a0e9c0da92e104dd4f1e39d8bc69b4306fc6d053bd9f3a1da43b585f6a57317942ed83a725714dce2188dc09f0b3dfc7c25285918222fc15e507ba50a021a7c2cd8d06c2078c122828b017a3f241d383dd0f32091437386ef1bfa4c749c08f849b1b3afc0f141ef85720c820f1c11703c636340f7937306aa2e8c39e879d1d524f1c83d5373a67207be1af835303dd363608b8d8d164a0a7408b8d8d14da4ef49b993c7822e078c1aa8ba3274616f439e874b1d514dce08b8d8d14da4ef46c6811703c60d545d18935126e0e9c39e8cef1d521d2c9e493730b7a0e440c7824702894ef66c6879ca6e70e2c15d9372a717137424b426584ca0e4286ac2af16a936360f1835306be0d849c593a30b7a1d2c9e390d5277a0a7458c89bb169e01d408f8d8ca78f018403393c714922c644dd8b4f00ea1cfc6ce53c7853a298c54a8a890e7e02dc70553bd931a298c54a873f023e38ea9d1c18f00ce06429c5c1e306be4e2c1d383dd06c24e8c9e293c9277a3ed41c89061020a05f49d7824727924e2c9e381451376155c5a753bd99b2318c9de820314914f261d38113015605f29e3c247028a0a744c6855715294f160439381006e05f29e1c86f1f0246ca9dfc27d1d414ef666c8c630f3209f406d8ce70dde33829d1c1e306a60e9c1b0838b05760b6413693a3275f42140c553a3829216f49bf538b92020a744605381806a021a99bcc69043231c299ac3a727794cc639382eea3eb0a8414e8a9a9cdb19542fb41e3822e39b48a68e0503c606d41d382b905da045c1eb893724be2fd48fa855713dd47d615c81031f1e15fc9c5514d9cda06d4702914d047e18fc7f78069270145361d383d71cda381449a893700c645348fa818b210a4cc47d351f5a66a06d41d393a31fca16f48fa8190a66b06d41d38037006a4eba8fac14520c24cd28a6ce05074e0f5c8a691f517462c9492a8bf517d21d0c899c6bb1d4139b61d383d7267138161d383d7164a24d449b9337036a08dc7028ba305720c8c899863b0e06184496785f69c0b0e9c1eb8b25266e06d411b8235277e27bc19f8e59054209ec13e8bfb1c0a) (q (ReplayFast.packedGroup 6 0x2ff438b839b17d202dc35d85b72392220443887710ee619e42b586ff098e20ba9b5c57d26d548461b29210a8471a8498453958d764fd28fbc007002e046a7a9cf53248e1744a1191f717461cf483a83cb048a4e547545425a46e494408d51f79ea61744a118935126e020490692470c2e0ec42d48767079247dc1228391234a0b0415f80bb017a1cb49898fe7015606128fbcbfb23ee2c92a11cf53279617461d885d0a4370eb41cd921b23a62f845f7810d26a5440643e866f20d13d4ea0f942117fa2fec5f486b709aa3dd45f08f4f89e219fc7a98f4f1f864402a10d3cb283f0e8c2e852d1875e4b42a0ec4f125fe3a4aa0dc6b51f6550661d78390a82f07741ae92daa82b06e413854138c3a1cb2736c65b1cd95046136866f281f186c354540d802e004405f540b8e32313a0f2c3af0d4e07943f753dda8164f745b6540b868a0ccc5d14fb383ba0f1c7e4470d87723eca282c5050e19502692a874aa80f0f2c2f585f10d864d3aa02cc43241230caa01c71b0b2603e48f354018b6a16dc61e53ff8f32477a9fec39327d547f61e091fc85030adc14053fb813a09ca9fcc39b24354fde0d081a3046d4fd623b84cd09894fce9ab8f52a7e306dc0578270a6af4d5c5aa86b716854d5e35c93569f730f147dc53ef823e4dd29f6c3a107b90a0639e8280a7d70ee49da53e98ffe3e048f553958e061d247df9394a47308dc91c823ca7cf0d141a489eea7cb0f0c8fe53e38d6a0a329f0c3c106b20f629efc63d0bed4f7619c8b60a7b70f247be53d98e0649743a44fdd878a3f729ead1eb18a10a560ee8294a78f1fcc41a53b5868a0f4a9d2c2bf25c54de638187290cb6187c11b5239807248e2888c13322214dd61de874320de46ca9adc31b05154d261379345807e499e30a81caa30b06a416850e389ca4dd2184c3b507a5054615b888111061fac3f982d302a20c2284ac5db0e513e8602391849c0b3e8416841eb8012004404341e584e609bc08bc03f1c65020608b81e501021d9c1d581eb05720f1c2d492370722092c9748e05065a0d4c17487f12769381608b8081075616a40f281eb078e0ae43b3839104964ba491b810521c63ed4928937925c607748d383231c0a42543f887a0a12b0f1c15c81dd06464b8c93587a10ef242549a286f724cd381691b810524a20a4c2d483ab248e49ac9a489371c0a39ca9a4c7a9004218ec030823a8e3f0fb41f3851883d7020414981eb269225ec9da41eb810249445eb8293260616a40f283cb022e478c0f583ab0e3e1fc43c280b321061b9c934471f8e3e4d6a0f5c1e50102478c08b81eb27494ef639e93c6a76b1e84124c2491ce54de69bc934983ca02048f1811727aa0d7c54d51e387863f72391d197276a02ca38fc2a723c626920f5d2470e461c7c1d5920d0f0607ac931c937054e23820f5c3ab0ece0f2c7da85a924c64b0c0f0865503d60a3c0c290ad210606ec11c534585720084930864126914bfe61093451865465e007800501653c563a58f148103045c0408aff25fe0a9c5fe4081a5fe465c040811727b5020604093bd25fe0a9c981935a81034bfc0f283cb24aa02045fa874b17461e743a18ea8a77b4bfc8cb811727b64bfc08b9197065a4ef29cdc3cb27bd4bfe9cd919706be0d84151898d26064bfa9cdd19706c2045c4d2856126062bca8cbd19727aa4f729c8c9790d6e258a8cbd391054e07948cb82b92722481c9ea93d8a723045c46f88e103ca465c15c920727aa4e9497191e1027a4c4c9cd5197a7aa079408b9391232e4c0c9f088330b7a0a9c89a53e1a7aa0a9c9eccbe90ffa24dc49a914d17c125ee4bd93d8a32f465c9de5391a7aa045c0408ad117d245a49c850e78752439a9efd3c5017a01840c553dd97fa045c9cc53db86aa4e929bcc1172749439e08590e7244530469bc85670ac230429bcca190abe27f24bdd37912f54f669bc8ba2a7af0e7c82d53d58752416c0f253d38e76377a9e8c24b0152432a9e7c4a50d5d4f2e98f8ad105562fea9decad115862bbc1cb93bb877216dc1e98f77235d4e969a69371a6e22b427f1c3ff1fc5481e0a19206a7374bf4010539797d24e463fe8be0a70b185c3555371854629b29afc06d051d4d6e4f7856117dd07ae9a78113020a4c4c934828f03d600829a7c1a503460a329a4c1e7240e019c14744b38c3a12ca99cc6ab09654cd630d86aaa667078414750e38ed6438a994c143027a00827accf5900da0a2a98bc76926652a6e98b8a3705562a6a98bc2a3055e2bf27acc2910516191487b41e5822e07947ac50058b3e4012982c005017d09261249246a5ff158454741e583ca0d7c7ec52e18ac2311a388c7110bb14b562d383a927094ae64f7855717e94a1639e8e709eb3045c7ac8fd8a3eb140c2c351e18752044c8f051e38e4a15845795197a6be2b428a6d3030752169c8b488370d664d3c97c495792ae2564010513593de2fbc2a68bf4a1cf43548cb82eca1ab0bb430f82f0a0f701bc0a4437987920de2839c2b926093f669a48fa79f4e2c923f8c5a50fe13e9e14f87f585322b423f8c69d0f090a061dd8f810fe20a043fa4f9b80be021a7c2c59f09593df62de814703253d661e28f7c9b43191c3a44d9f878a3eb227ac5730a350af62c185790a3507960e08299053a28da0e0ca4905462ab208bc117074e16a40e087850d3e) (ReplayFast.packedGroup 6 0x3f7a170c2e5279a0b829c3c3bd161d41f61f481a32815386e2b2907c9b9b0bbc7c582ec9b0f0e5c9c34d678206359a065c0d90196361a061cdcd0186386aa1fc64b0bed4cb65f9854917f1366e254932c9aff366c6bf80db1c0d0b661d382e505b14c7e98f8886a03340642e1543d8b624802a1dc38506fa0bbaa1cc017001202caa13c1a1284d50de2d48784a86b065c44654338772406a98cc3a9263150c62289118a66f4cdc10b821b1a3d50be1f685f30bd21d2429e542da6f60602a15c3ed0be617a43a48546a84f069413754218b1a162c59b541d8c361ac26b3c5031acd502e325868ca80b16a45eb809725d14ece308861505dd10169d984049cc70eac73153f385d21fc29f3c35f0f392fb69f389eb0aa62fb29f3c55d0a9227b29eecd7b01aa36c29eac8a527970a9c4565261875649843c253b38752044c020817c9af335e4415c0dd10554eb62d284aca74b0ea492282f105de06849bd536f83424dba9cac8ef0532233a9c7c2a7053e23229bec5e30be21ac212cc61b04b1359e15d8d669b3703140668d9a8233044408c8086a6f34de4156829d16394de651f829f14c94d8e01e9362a6df068c11a532d8c324cb29b4c32d07a54c6e2b2931aa12705b40b59092a6b3019401c808aa637154450bc55b142d37a601c938c85c30b8498d4985930a0ce44c34d799af237a40678d9a9af3035406d8d78a6a715442ad8beca66304d429f532b80ce01a40f7530585322c8a920d24126094c8e1d48fb526b20e4298fc8290b854c16982829d053228ba982caa3054628f297fc1a1034e17d42f193309f534b5c1cb8fa8a5cb159497252fd8b1e16342c58c2aa5cb156c4f5470385e21c0c86a937ca4830a9c14f82ad145548e614f82a7132541d6007932a8f0317cc2f0872c83a3074477745a18b4240943c043078fe60c1a7a7cf93038a05f2187c391061e0a2a6bec61f0e512a6e54d940b172d2a6e38b8a9a8f6b00a43da47cb80f21f2c8184c4d8b46060a0dbc1b7275925de055810902f920ae06b80d31af9208e00393048fef05ac0c747e18072021a384cf9f0e12161a345c2c5072117461998f1283371fdc2e8819b241a19e4a1092d105622f5c05380a3246e04041d88f6d24a225dc4bc9323189a3acc2c88c43280a208c4158ddf16aa1a2c3f04ddf8b6e02dc9ca419b8ba2066c0ca82b114492fee06b8dde8ba350843fb920d17ae099c0539237248e17445fd92d117c213741d78935126e1d9c7a782df07220f2c83a4f4fa4a21d9c1e493290722062c15f931309e21b249f94c57a46e040434592588ba317443fbd41f0fee48e462b47f7a83e066c97282b103364bf4a0f92e517d216dc26a8f4f0fee4f2a7a7c19b283e4b945f484d50d6e50849208f751e9d4bf60cd941f25ca0ac497e5241a83e066ca108f7524814bf6a0f9074a5cb2fec0ca83b9144a4da41e5925527aa2204438931f1fd24eca91cc2b117f9486e92c9239282d355638d80f723cd1fde1e5925517ea2fa449a89371eea3fa49c78be109e22fbc5b6859508ee355427b87f724354ae68ab87c882ff169c084817ea4d304b49d25239834e48e2920cbe1032a281a91cc37f057e20dc989521786be485a8c2c13900be05d285ec5bd26dd40a61d6935285033dd45bf419b8502066a7bec5a3075a02ac9724f538b7a42da54dc7151715066e54d819b01023df47a990bd230a0ac45ca8bcb07264fac3ff8f812051461612292d107723ecc8d280b505621ad46198c4325fe473a85ed369033540de1c982d2a05346c46214f7d83363d4c15883ad077202045ca8c5707264fac38b87ff10023e0443887e90ee215a42ca86790f1a4c8c7d893569ea74c7c0cd482f808609b20bfc0ad02fd1ea61c9839515751a2e928931285033dd4a0e4257872e1dd20cdcf53283e066c040828104ae0ec43c18be1241a1a2c34f85a917461cf449a8937105e1b043748be90f521334748482f84ae0ec42d483cb0adf2f5c92892e9210649a212bcba327ba2db415b83bd17fa0e6c38b882f0ee640a42b4856d235e1fec44087eb05a2165412b856f17c120be4378f8123622fa2140cb2528562e8c9ee83bd16da2ff41cd8717050221bc3b985690ada16543fd8be1048615be7ba8ad085030e6c7c082810ade46ba3c3c5010b0d1316323903683373d4ca0f882f033616a41d8920d0f061a7c5eb925125d2420c97e419b9ea6507c0cd882f17fa0d744f7832d098a197485e44c583ba2fa42db808116da1c5c1cd83c7126a24dc2628377230a19e4814886f10ea21dc7c0882b0fda1eec16892b9028e3df405a92390d6a1b043c393f50e662f8419582c10d1948e60ee81a9047201cc7d986fd15a2131c12d80dea30b0774262837717d21c5c1cd86ff284e13945f085950ffa1fa45688875075a4bd43f69184a17b159c5ea44c597d216dc38b839b078e131433c902910de3e043c6878b25721ad439981470fab42f414644c58b6e1be437f86b5098e1e34440888510e21eb43b992b90ad63df405a84c4833720bc1e381dd126a24dc04092410b520ec4923920d0f061a7c34592390caa1f543d4819aa48320bc0408b6d17fa1c5c0ee8e7327ce04cc92093791d4d20be417942ba41a1a7c7ec482f964a0efc0408b6d17fa1c5c5928fd9105e1974a138fe928531cac753542797aa159c4f7482f96da))))) (q (q (q (ReplayFast.packedGroup 6 0xe2429d4603837a08c41118d0d045a347c0bc842b10be357c17f838d07120c8c1c7838329020a3429dc3d719c60f4458741bd8462088c686827d04f6356ca408ca482f308c40de81790a7634fa0bcc1bd046207dca3786cb045a347c1118d0d0c06333c72e805d0c6e468476690531d9e05e413c82f91c7e14948628d5a8a7706f411881f728de1b2c1168d1f044634343018ccf0ed244fc652827b00aa05e40e9905d0c4a0be429d8d5ea27f08c4111822d037a51ac1f481f728de1b2c68f8d0d0c06333c01c876b071e16142bf83890af20684a40828d1ab651f4318827d03aa44fc17f84c51abd44fe6ad8d310af2160c30d861f1ab2357428c85090daa1bec5a546038ed6016472182fd1d9e18940e994711ab506f60de84298afe0e240c741bd83ee088c1169457109a3f5c21486250c5a06f4a32442983ee51bc36587690852180c85381d905f238fc89f86470a7714ec3a8513f9cba07dc3658ecf03b20be40eb82790e961dac2928417290d38fe17c81f728de1b2c7678e5d045a38fc6938c9d1a46520468d8ff78e86414a71fc1f728de1b2c7678e5d070615e482e8cab1ada52046a390530a4a4b140c046038852088ca378e5d0c06342420b85251fee51e471f4ff7871e0e0c2bf83890af20a349bf81829c7f088c11694608c07088c1168d0503ee515c4268fd70c06517a0dec22307d200e43b587690af2160c0d094730bee341c30f81bd1a2644ac659816701d244fa301c3e90ed616142bf85790342191c42f84c528e6117430d861f1a0e342c68786031a2510a6a418429290600040fb8223045a515c4268fd70ed638fc02e8ff7290a09f4a43d4751a855216a42838307120f5ca4383d102c652227fbc38f07120a3432094731a5a17fc1fd8507101242e465c8d4502ce3fda71fc223045a5214a41800103ee515c42787e7109a3f5c3b5838f0712342402b8c9b291609e4146864128e6341c95a8481290e0f4471f82b301a609448568c80a917521c2bf8389291552360698c80a917034c9bf8c80a9132c7404289aea90f337c02e8cd8a90b346c02e8d04a90708b4a2e5481871208b41f482310ed61da41c1857f0af2068432191090d8617dc22e861b0dfe0f5ca3fc5c9210151f6030845d0112495423c54778c861b32a37c84b101608b4111823103ee515c68f8d0d28de34fc07d8231044607dc116884b28ae3434405946f1a7e18dc02e8d5f28ee075c3ee881f20a61494a3e94798c8251e2a3ecd0d071e0e241468d5b0506329402f80bf012e51ee64580d319c551e63b48746a8ef08c46af82231a1a1dac13c827d1ab651d632086cca8e71dac3b481a107ce18842fb46038c06142424383f4a8df08c41118d0d045a1dac1c785850afe0e242bc858303420fa4a358d3128de357c26285f90c36187c0dc85191ab2357428490b907ea00b424084871916352c856845d0516329413d8b2ca8df08c4111822d07d2347c3b5876907120e340d08733064651bc2fb861f0eae3572a38c2790d9951be68682ff071e0e24321828d1ab609f4588841b010a2c5c4d6852b02be333c9628cbca8d70fa46868d1f0ed60e3c2c287690afe0e242bc838d0342188422c84c50bee357c191864305fe0a346ad827d1621515e3b585850afe15e40d0945707d2519c31084c528b9519e3b594671a0a34643168e0f20ce348c3679054a8cf0fa43b585850ed215fc2bc81a128ce13142fb864328d651b63ad8d38a8d7383c3ad8d6ca8d3358c7078d32a8cf186c30f94670c5a1d84689546790d2518e3b08d64a8af515ca31876528ca1dac3b38d1b1a3217fc8338f630d9e1b7c7e18d1d1a5634843cc87a50d515196315862d1a11518e3b5876903420f9c31085f70c825172a30cd0528bf1d6c68a545d8eca516e3ac8d26a8af515ca2cc7651a35515ea2b87651a45515e31586d91c1e19442fd94570eca3462a2bd45722b21d9469092831a39515e3b28d04a00309f480045fd8bfe17f469b54559eba138c8c548498c6e07e40bc88492575514e031822701153b4e76992baa8a3081402e90d68fcb1f94159544f84ba40c2a26c055040a09ec86b4f2780c600e479344d989b219fc7ef544b8c72191411c50d78c5a435a9adc38b26b551261ce86811fbd511e19c8308a55316ec1e2818e9e6b00a430283fa8f97097410787ca822f0b9c08b4dc783f64aa216ac061006e0b526dfcdbf288e371a791cf231e6a110478d544788923c6a6dfc42f087a36fa3f1c05d04fa3b3c3f182b29e47103421a8f22a88b0be43658ecca887017c044544181ae39ca829c63720a5502e11892aaa4f71244016927b081149e693c92f0a63f3c042178ef89e7b3bec2178ef29e473c8c2178f349e533ca42178f3ca0334c7c9004ee78b2e1462770cee7085e3b82761c5b120313af6761842f1d7942f61e290bca4e716740c2486da4e61aa43b5886ca7df0adc9f753b58742452a8a9c3a50f261e0a348c69122a51a8e35187210f094b461c993b4a4ff1e8496842d980d249da132c2650af20b62888c35b222148fe2d1923e861b01441865269804e49fa823c205208d0d761ae9268a80316c4a0051c9877e47229e6c59725d94a4630892908a0b0b0c282409580ba0252896c0672259460e0199182a3af4d3c8eb51bb877a46ea3fdc3bd0ff545ae08e916a9f4b0f8c7d24fdf8b1e) (ReplayFast.packedGroup 6 0xbac2838cbd02b601e43d98fd71e6a0fdc6ac84810d6121a620c82250442347ca39883b8c921d746af41bb8eca10640dd94730c920884a2d41bb887e18ac20c822103ee52b441d8d191a4a21a40dd81b5196e521c8334cb7805221347eb92b50902033c0628c832106327241dc1f7061a20ea434c7690ece35f241dc165295a34dc21f862b00a207dc434883b251521a6410881f0f6e214403c80cf10d200946428d33196e24c617590cc9077149420c843f1076332ca3687518ed2192418f8750907714943b4883b126234e2a56c419044252b43b08d18a95b07dc18654ab8ed224c2a43c6cf290d52a61f4876b0b0a15fc2bc81a10eb23454262861f29331d7c6894da18ed23682479c44d18dd10660bc949911e610643af8c768833526c20c54a78ebe34daa52c5ff089643a2a51c75f1a8952768538ecf293952866a287531a8d52766a78d3d2212328aa4cc4190ed21d9ca4c949d293f035c67454778ed651daa4ec75f11e5526e3b487672931433e3d88e5d219e414aa4cc2e71af93a7636f92a4850734340278d5b1d9e1f740678c8b103e18c43108e9d1a7e1efc1418ccea90b34343b5838f07120a2c65286cd1f5643c63218d3ea10b1dac1c783890c86442414586cc91e71064117817911da31c2141cd0d071e0e241468d5b0506329403380cf210a322a476c0d719c5210e31080cf19163a7406d8d4a8caf1da43a387490a4a0be48264419883205e411e4419883223cc2bf8389071a160c0d0861527be210c32a863b0cae18e419188ed0a7a51f48788bad28df1cec6bb50f18e7a35da81ad03513aa0ce44f248ed871a0e2419181a10c2a4f7c2bf8583087a351c29e946e9087068430a93df083223cc42181790ed61da4a3985f711da34b401490f10856111469e865f22531bdc6a450f183ee1da48788747028e1d22878cd091a8e43c4864c7dd06524a02476c389071a23b4014843321920c8c894838d07120c8c0fb80fb290a197439e8918a90b51f468b54818e764132894c1f7071e0e2468a863722521974347828d1ada09f480086b7120944a632f8919067e21fc6bb827d0dd635b2864c8ed086607dc3b4838307121d9c3a387490a4a04ec17c904d02ca225c32e8d271a2d4136826905291db07dc3b48d070c6e23b469c87470e92149417c86031d9a432494548ed9a0e18dc0fb90f10fba207c028873b1a76105ca3e84390dee34ba20cd48511e605e40d08c710c2a4f7c636841928e623b4635441998ce18dc02e81f7071e0e241c686550c7618e41918c79051a31d482e82ff04fa1f7458d8cd3103e149435b841891db0fbc9ef8c6d18ce1dac3b485f711da31e4301863700ba07dc3b4874722521d22476cc670ed60e241c6873305fe0c8ca4c891911da1974a40549998da10ac2168c6f0cbe525e37b8c7aa7bf1dac3b483e927bd52563b585850afe15e469c8d2d07d21312a49c7690ece1c9aa48c76118ed523e3208c74a9171d6c63c48f391e63464a3994851a3e1954a43d47d1a5523ce0bc823d02f231a4a438d1b086634140fb838f0712068430a88f30caa195c31c828d1a4609f480094898d6e2cca479cd0503ee1dac1c78769071217dca44828d1a4609f480088f30d6e197448254898d1e1bac69548ed871e0e2435a827d051a1cf447654878ed61da40d083e9290a347c30a93dea90b05e4327823ca90712441fc50558ed64152a40c6c318e94626225918899933f5c3bd4843871a0e2419081790afe160c11e81bd1086195431c863d0a8e3324a3e8d7699931d74664546f871e0e241468d091a860bfc13e8cd38e762c5a664c38f07120a341c683211a0a332468d8d23060a14c4a37491b9a7610cc63d484383420e341c4832102f208f430a81bd0ed61da4a3985f7047a15fc2c183e90a8e0e341c483211086334ca40891b18f2351c2198d389237246c17f8305199152066338d090866341a421c3e9071a0e2419081f708561974421947d1a2e15fc2c183e90a8e35dc17f891b8e76246aa3ec38307121d9c693c3d70f35210e6828cc91a36210c6934cd38afe160c1f48547071a0e241908919129a1d0c6938d1505fa334a301c60318d610f46964603885e112463641bd8ed24ee20bcc223045a05e42158603037a053c1c68389064215fc2c1853f0e9506f6a4181bca8f7150486f5479888e1134697546f84fa2c5aa35cd530eb63472a30cd2b0eb635daa2fc3d119b9180e3018179085608b442f945d0379180e11681790c0606f2a2bc43b19bd44fe89f8437088634b289fcd3d086234ba71fc43b088e34b2301c43b28b114ee13b8272837b05e41168223046207dc68f8d0d037a34fc02e86370a760be417f8d5f0c06176c3208d5b1d9e1f7440f874b0856149420c84b7085e352c698827728f514ee1c1857f071215e43b38e3f07ae35843cd879d0a76431637785c88a7734341c78389051a356c13e853a9c7f343469f838f07120e3419186030e8a19041468d5b04fa347c1c1838907ae338c1e885551645180ea39842f1a6106f611882231a1a05e4215822d037a180c13e827b1ab6442465246039a1a347c66782fd071a0e24190842b071e180c884828d0a75180e6868d1f199e0bf41c6838906420e3c71f41bd8462088c686822d1a3e05e4215838f07120e3442f8d5f06460bfc0de86031c7f0a2c29dcd1f0706)) (q (ReplayFast.packedGroup 6 0x194c2fb8715117933463b388af94ea1c5453d4713881a0f943b38d4b08da18ac36f8a75115e29ec53886510e2619f47bc41eb8bfa07ac0ed4cc38922312e543871514fd07ae021817903d603f40bc91911aa21d8c68e4b77805a520a52ac6f11aad17f60bc81db232203f4a60876b0ece17f4243848914aa185453e92ab0d522a063788c9494fb185430181790ed61da40d08d6514fa17dc31f86391a1e45646b14a7d8a1222f252bc0db18b52956244848702f2464452a8a5702f246449558d2128c6356252bcc8319221d846454a5582f2464407e840d0c061d9c8b082e50c36359452a94cc8bfb03f4a6081790bfa29fa52ad4c508d91f066b584b714f917f60bc80fd298222dc3018a71081a1dac3b4857f0b06068423486150bee18ec29e854b1501076e07e94c102f232ec1fb82bd03b629fc0bc8767150e526c81e43f782f2121c2448cbf255631f20edc0fd298232ec0ed87690ece1c9c07e8cbb02f20e0c1c682f1039600e401f8c5f01a231f20edc179070615e43b3838d0b06186c30f90d5197e330c290848714fe2a1c38d8a5481fb210c07e94a70b0615e428c80fd03b60fdc206860302f20c342fe87c114ea11bc01c94d50ebe18ac6618809101639743df917d19a11f06284850b18ee535466145fda87e03f60ed83f7081a180c0bc857f0af2160c69888430a3235742848a7508de03f42fe87c10a7e333c2948a8c8bfb347c6ae8383071a32f417882cd14ad076e1fb8c4b1a6210342fe846f0c0615e43b38583108614646ae8c150ec614243aa8b771a3e357c17281da989717f420687690afe160c3af8759108631dc6b9820b1f22344a408c21b18e517f642183f70af2160c28c85fd1a62357407e87631a3d1f06030817902ce1f8207ec5090c121034301857f0ece160ca6a8cbd1c3a20443e094d70a7e333c29480fd0e2e312aa6bc03902f245f22fec5830af2146401c860302f218ac2fe875f1a6e535c3df8cd122fa50faa6bc60310323f5c70e8cc329aa1d9469254d582f25312a69c5271a29534617c85252589533e028802502b601e2943c7690c924a1a0edcd31197a44ac40586cb1cba533c31286490c8234346ad805d20a63b2429281db0e95533e3b487470e92149418b90531a19076e17c86bb03b5533653d8a750e36294aa62c03903d70b940b681eb0235525e0408a5a9087187c421519b8ece1e628b0c04322c123f63d2879887ef23f43aa949711fa1ccc30a88430eba3b2c40c8fd70c0634dc69283f722c6142c66143f780523cd41fb94cf0902531247ed4970c2a103430181790af2160c0d088430a3253348cd88fd01c64aac0678c9291fb1dac1c787690afe0e242c1863b1f2217dc33086f30dda359414688fca99b10343b4857f0b0634e431d8f91299a341a8cdc5830af218544218519292e103430181790ed60e3c3b4857f071206848cd863b1f2217dc33086ed051a23f468994cd8406195a47ec509117a0a7447e519b8cf2466c2c185790c2a210c28c949702f235cc28494d30c72534436a94cca9a7198437b8d76a9a3194c31f8a9104063452388c7111015533e6b2875501c5533630181791a6a358c6b680290c0a3b2c40c8fd721723874a64cd6b23223302a61ccbf232235928cdd497299205e433381790c2a466c301876b071e1da41c481a10dee530c45985f70c7e0a34a598d16a9871bdca61863f2997080c68b54c9a92e05e430a919b298f035c67354b78d761ae460554b384fa28faa4bd497296305e401c84671bd2022c03094b2a92f18540bc9497296231dc330863b0eaa31e2a58c615108705e43b4876723220af439346038856210ca5894b71d5a180aa62c76b0ece1bcc35454c382f243aa8cdc639233535f66be8c6ca98305e42c28579095e4aac25654bf887a10d463754bd98e210f469f54bb819e322aa5cc43b18d952de7ba94b1108605e48bf8602a087410c637843f1a7952c61c494b100be15fca5ac061032552ce1c4857f032552c601c842b02f2022a331c6f30cc552be69f8d31085a352aa43c2fd07a22972958c3830af20602421c42b1086521c958545b84fa292a421d45b0832114c6988419108552b63ad87531a32526c69b54918ea635aa344c66d0da21a22958d45b18d610ac20c8c71089a4ac4637548b8ea631da958c17922fe18841c78383256214eaa43c17926b1516e223817908321124638842b26b110660d0861527bd06ee3778d4882f310640dd8d7d02f110660bc8419044208940d08cb70c3e23b406b8ce90ec2336aa1fc765266b1d7c6924d7d81ae337a4fac9ff13ea1a144cd4cb78ed61da41f4943e82f306ec20c8221044a05e43b58769034231c46348c6d07d2192ca4385f685d71dac3b393350d5209a42408c5b005a4ad20ddc1bb02f2516c6358cb708320894638862b044231a40fb87690ece522c3b08c7718f635f439382eb28fa141c62f86cf2161522e20c822502f206ec638822118d2521e30f9490a8db19143b584b90d9a0a2462e545b883208940bc81bb18e2088463494730c92522a65bc419044a05e40dd843b18e106ee21e81ba8eaf1bbc6b041bb8832089411081bb1a3e1d5c30f88698ec635723abc419044a08840dd8d1f00a210343b4857f0b0621a46988cb71aba1d5c7c88d5e996f00a420c82250442347c0fb876b0ed21d9c6be8727036a) (q (ReplayFast.packedGroup 6 0x185400681cb002a0e3c1c48217040231bc68583f7052249da270c04901fa13843758d5689c31dac82f404983b603f4a6081790ed61da40d0804909c2185431c90590bee00343e781cb0c121b0c1c783830af21bac13980cd195a3f54a658c7b1f2e4e02304c76b0ece1b9435445d58ed60e3c1c486c30d92191414544e18092076c07e840d02f213840668ca51faa34341018c7108d237a2270c04901aa076c27080cd0232086c10c8c5d193a43e41f08cab0ea632a2270c1db01fa10340bc8fd509c200fc304821b0baa319a304c20503b5175602f87c089c308146404119994a081464d404982f2012408c8d6325560354647411980920464208c0db18e9046620984870cf2046402480fd29821bec01c86cf0c0605e43b587690342185493388af0972329c1fbc05f02f215e445a41198092103407e841329821dac3b4857f0b0606840f88d63090e04646ad86150dc225742fb863b1ada1cec29e8c2e8233104c02480fd298207c46b18487081a076c301864f0dba308c60084b908da329c02f81790afe0e2410c8d230fee1f82024c0fd2982104c2068119096e012430188bd03e2356436b8469181507c63b58767281d012607e94c10826103408c84b703b6180c0bc876b0ed215e43b3858303421b3c0f892ab0c361ac437e8415009248144a3895508da122410c8c8322c20f8429083f71922143c4b04049882605e4955841503b617a402484890432086c1028c8318b632041f0864919221d4c6494049882612dc0bc92ab01fa530430d84150bfe076c206860317fe11b4208803907f2072c7eb8048882b035464544118c3605e49558031005a31f446391610432320a024c4b70c5e180c0bc83890ece2064418841509c201242df87e11f5a1e720f8c0fd2982104c37d8119896e18bc30181790ed61da40d086150cfa17dc82c8955090e122443086cf0c1223e40f8827902321044292873b2956038a08cc48702f200340e586030ed21d9c40c881b1fae217435e85d5023235948c8872722760fda08cc4870ece259c301817922561c541fb90e912c2046463948f9871e0e24687828d04fa23e2430c6db12c919f630a84b70ed61d9c31f867d0d5222f41c78389051a218245ec4870da6308a430cd0f0db609f45a2467d8c7e1854301876b071e1da41c481a10d9e194c457848709121824687828d04fa2caa304c17925562a02209c0fd29821dac3b386091a6218542098d330d521bc469d44138c1234c407e8d2f0ed6104c36786d320be34d2209c0fd1a5e22f469a84b7117a34d431784130c1234c430181790cfa218440f8ec9082a341c024805100b618fc99f8c6b199604cc3f048bd882605e43048d310c2a06843b4876b0c7217dc00681cb1faa341c82c81db0af2080c63588b59f2e1f8233ec6091a62185407e94c10c0605e43b58769034222bc33e86250c7218fc69a8d070cda43b233ec76b0ed21d9c2fb905912ce259433e8d3b0dd634d431786bd04f209f493b8d06915f308c5ff89550ca617da209c6091a6203f46978603193e12e420988af1035104e02b8769082a104c31286330a4a1d1c69c48af8ed621749788d350c721b0c3758d3a8c13076c0bc82190436081468c8c6b1a0e018c6f786088f8311a404541db81fa076c3a0cd2f0e6b037466e467b80ae12e48574609a95a34e215ece5d0d963fdc76641db81fa53041f2860302f21dac3b487670342076c01886090c0a1d0430a82bd090e29c454388b7116a0fe42fb880b0c4a18e431d8653150a1b4c33d8d6d0e6a176215ec7410c2a18240ed80f701fa5304301817903421f0415e94928f8303dc3b587690af21d9c2c185211aa233442878c4b152622f433f85f70ca62a423a0c60903b600c407b80fd2982180c0bc85790ece160c3a0861f0a421f0431588af1aa2143c5498a7f0cfe42c2457d1391f8222ba3e0cd4b1aba121c2878a7e8e83182430281db006203f4a6083e50c0605e43b587690ece06843e08a4d1a96121c54388b7116a0fe4542867b0bee202c36986250d96356c2ec904f0c8234346af87411d9929363e0860901fa53040bc8a4d090e1b745424a4d8c5618240ed80fd0c061da43b386df14991f06304860503b600c407e86030ed21d9c3678a550c561944858884d0a0e143c7eb91390f81295636786090c0a19e40ed803101fa5304206860302f21dac1c787690706352c2438a71116e0fe4236880b101e00e442b81c904a2441c6ad904f04e6521479d8d0c8c13076c07e94c10c061dac3b487670c12353430d86a90d9e29546a5862b149b42c4283850f0f831c9c6a846099086076c07b82bd01fa103430181790c12193c234850b14e918260ed80f7057a03f4a60840d0c0605e43e086090a1e29d445e846914fa231e0bc876b0ed21d9c0d092ab0c36322c2fb86530d511f060bc848914fe143c6b287c1227a35720f5cd591d5e038a0edc1790af2160c0ed91910a3207aa457c62b0dba419a304c1791aca4aac64845fd80be064a0f5c17903b6464407e94c1081a180c3b385fd1aa207ac3048c89118e11b445748c782f246446a88767118e330c6a648c78c2a1c4e3b5876714aa1aa2304c179232203f46a886092982180c3b5838f0ed20e243b381a125563534389861522c633447bc88c70bee18fc31c8d0b051a353c13e8a4c9ef31dac3b48d5728fa) (ReplayFast.packedGroup 6 0x1c469f81c318e101c620c94b118d9008e01683e500460124301817900e234b469f83e30c0a18540709163293632e46a2912b101604a46a486f70cc104a631286390c7618fc6a18d471a1219b4380819f0bb103860248d1b01c218ec3ae8d4681c3012468d8615004605e43b58769034217dc10b912911861b543618d4280e31064016821d1ab634c401483e5004618141f4860302f20e3c1c481a124f6322c01f81c70986431c325851f00e232dc8eb8fe105f2187c070852502823574667804d02521f0c3bd44c39a3e356c686863104fa059443f41c7805a130c20c821d1ab634c4a4d81c71aba34340278ecf19921f5a261c41900e64cdc10181c71a190876016841907ca1dac32187570d8506ee42b8686805b0f94024802d037634b469a90550dde34ea0ddc02d07ca06ec10e425980c24ab210ec049043a51643b58258843b1dac10e8259838631d432186c30dde31ea10ed49b0092528a0ddc02d0c9e0f94024860300e609646a184c3043a526c6a285790b0611bc28c85090376304a10ec0491a8601cc327860302f2346c10e846f037629e2261c6df0045096601683e5004617ec12c949b098613863af8d6a8907082c24144c38ed6190c36686c304f21b3c0e3821b0c0652a4241c04f21ad09661f483e50ed61da40d082590c4a17dc30f943e84b3193c0399337004617ec30182591fae213443542598c9e01cc99b80230bf6180c36f865110a20ca430180290ef6202412c9281293e05e40d0861f232213e212cc1791a32349440491911969071601c81790afe0e249c694b50115070e0bc81c2805b0f940bc802d03860f94016862700461b442fd860303420714635821b0ca2212c36582591a0e32dc18bc61f294d096613e915a838f05e42bf85830c96147c0388ec5062e15047f041c587ca00b401185fb0c0605e493d8483038a316c08b8c77038e3f5c4268e0f04b21d4c9438c78838f180c0bc90b90ea6000463c88731d8e319a0e2c6030bf649ec33c81790436383c4268fd7038a045c06b875f19d107163018179071e0e0c13981c7192244ac63e82e50389120e24186030c9e4cdc707884f0fce21347eb83e5005a189c01186d10d6a17ec0bc85790ece160c1fa8f352162123462f91910a3219e45498a7515221a1437c84e905660f343ce44838c06193c99b8e0f109a3f5c0bc84831012142462f919118ed123613c827d218e319a241c1790c060f9401186d11c1e21347eb8029256a00b406b80c5091a120c42583e30c4e19b42fd804909c2130c33e864b0a3e01c492f8fe08cfb1ad41c78389051a471227cccb7196513861c7838914e61ad435d8f89051a28fa261c76709d213e42db84c309c21eb454e88410b8513e642d88b90d7a2a242ec827904fa16c42e184f9218e20fc62c87bc89c316dc261882d0f5a21c442091d30b86525a016c0490c0634b40168e0f109a3f5c6be80491a5a05e4270867d1012464465c467d9a3634b41c183890af2160c6a2851919be0f5c28483d114d113860248d2d0c0615e42c183e11a8a44ac65c851929a900b60248219040a086c68d8d090dae31b2011c049004634b46a084e11a7e19f4636802d0432081468d8d090daf43e41f094a0805b05e49558c87005a138469f86d71a86180c707884d1fae4ad424081f10dea352236bc1790cfa31b49558c870ece1ba40f880c1194237a427187991a9119f60bc92ab019e321a270c1792556321c37984e1019e31b2270c179253d008e0bc8419004635649558c8b019e070c638402387d21dac3b481a10046190c2fb86c30c361bbc6b444139f124212011c1a10046096465b861b1f121174408425982f2081410d8c67038711749ac40238826070c0bc80231ac64aac12c8c8f019e31d2011c60302f2383c4268fd700461384014802d18e64b2c64644e18046180c0bc84e10392187c85c8d6489c30e0c2bc8043007e0612011c60302f248840ed8023256d104e02481a11a66186c175d4ad2929070e1f486030ed616142bf85790342070ca348e0f0c3632dc26294671ada526ca4841c3909a3f5c30181790386358c9558c8f005a202485c94c8838721347eb85ff0c0605e436c81c314f21174209861b03e20bac240802907f1104e0bc88090ebe530a0e1c3e90ed616143b4857f0af206840e18647098a481430f875f1ac9070e42586cb08260fa40bc838f0ed20e0c2bf83890b060684863864b0a3e01c465b920503863f8413991d702821502209c179071e0e0c1c4828d08261bd41398d0f259609f48ad8c728827180c0bc8d1704fa456c51f845d18f50f960248d3d0832352c07e80491a7a10646a583e90ed616142bf85790342187c262949b28d5076e3b58767283903f63af8d508093012407e81db07ca352c2098d51043608641028c6f1a3a342c87c90448827086c10c8c6f07c234721f2c0fd0092530430a87130c2a012420981db01fa180c0bc876b071e1da41c485790b0606846a684e11a9e18bc336867d0bee18ec31f8d531a160f946449345051a09f4101820118de34741fb83e122c6328c6a88cbb0a42130459f43e5833e18141f28b77101639742ec873720a519f60bc800d0f9e012407e8d4d09c2353c336862f082618140ed83e50c060e3c1c185790ece160c139867d1a3a458c08b8cbb0a423544287912b12e2222c388467d82f2)))) (q (q (ReplayFast.packedGroup 6 0x71610c81c3096e346c6a3852b22fa33320e1cd430a4e35b2094c0fb0046188408b8545231651cc01686490ed60f9c3b4904f0afe160c29e86e302f245fc7ae864f22a230fc2a58c38805b008c8c58621022e3d742a280fb0c9e51cc0bc917f071e0e2401686e3051a19348a881290ece2a2c52586bb1fb61382094c179004645fc7ae80fb0c9e462c01691510dc6188408b8545040a07246848d1107c2458425b8d1305d632ca016c57f0046188408b85450b0651cc320853d231603ec016817922fe04a40e281c323224584a1f41298afe008c31081170a8a160ca3986410a7a462c07d802d02f245fc3b487670e4e04a20e2c57f0046188408b85450b0614f48c580fb005a05e48bf87690ece143439381c48393081410c8d04838732e465f8cc5038632ca0e2cd451aca35cc68981c38d421b8c2938205152d04a63af8d650d421b8c5488c49040a534c68440fb822e00b401181791f4245fc1c4812908ca35641328117004604a423281f11a7e51cc30180fa8253045c0f8802d004651cc0bc8fa122fe180c1c4838d1d5a3d7409481c31a8234fc68d86a10c7218ec31f8d431a8e0c8c68486db05fe2ec20e1c1c3022202420e1c3830afe0e342c182f101f618ec333853d0d4207ac3ae8d2081f7347c07d883b1a1903ee10080fb22b2357c3208d5a8253008c7ae8ead022e05e4310858307c2458442a411781b6045a08cc0d11915045e016817918e64aac06a8c5a80931ec4a2290ce805b131c01194730c4205e40d0867901b607240168c710dba045c0248c6c822f31c41c78389196e190c63386fb18ea0a34102945a8093008c301947301b607240168c710dba17ec312840d0092319c09482050c82194463c82bd109501260e480db005a31c436e8179004645fc33c838f070609cc26394730c420f9c3b58769209e192437d8c7518f212dc5459337022e522a016c1c902f2008c8bf8679071e0e0c13994730c0607c4016864503b617543678049194234fc68485fb289901260168179004645fc33c838f070609cc0ed85d50d9e51cc32086450392189430180490972326c6558ca5023201742fd8651109639748684049804651cc01686410c8a05e48bf8679071e0e0c13981c9008e076c06e81c322fa01220e1c389071e0a2c1c6832b0386033464d8c97060a32aa0e1cb13053a297a016c179004645fc33c838f070609cc0e484c7071200b437d81c503b60a440e18b45053a2a2a0edc17900463e8402383e7071a160c0d081da838b07c40e28d4283e305e4011845926b107160e484c70cf21bec0168179004645fc1c7838304e618842bc8583038a116469f81f11516086468d83e122c2351465c851d05d7143461c41f18046071422c81791f42011c1f3838d0b06068425d8ca103b7017c04b8087200e3acc9b180f4839305e401180db28e6189402386030afe0e2420c86390c7e1b840948465011637a4a5a41c3897212dc653412998da31d4633866d096e09f48798ec881c3458428e404999b633b43ad8ce2805b1b743698d5a804700b406d8022805b008c26394c10092180c0bc876b0ed206840168615083234b4636803924ce03840948d41090e070c6a188af07ee076a0e1c76b0ed218e42fb895d0dd63522094c0490832008c26394c103e21bc46a440e1809200b420c8023098e530436786e103e23502016c049005a31b401180491a5a34fc0e48d41090e00e426394c10c0605e41c185790342038464381c31a12081482388b71942017c09441db897632820e1c04902f2008c6968d3f0392350424384c729820e0c1c481db1a3608640e18cde83b7012436b40e18dba17fc93d80c101c2350c7ea8ca0839301246968023098e53043018179255607c464386cf20923f5c42680c1194203847ea8d431c1e086436b8d1a81c33424a3281da805b00b40e480e083b7081485a41c987d2008c26394c10ed20684421875f0eb235946b981f103b6191c90240e1805a008c0bc8d5925561052016c3e90046131ca60876b0ed215e42c181a1005a03846988d5b090e190c2fb861f1aba146428484c70afe15e467185c90b82309a070c0e1039234d210ed109032107260d087690ed60fa432183170bed03860d080e1196e187c0bc875f1ad63f540e3c57f071206420e1c3d707a2299a070c023090e1b7433c83e9098e530430181790ed61da40d080e10c8617dc30f9499040a18b432186dd0bf61dac328884d1fae44e4000947121ad038668886fb040a2a12038c27928ed00b6011802d18d6121c63886d30d6a19e426394c102f20e3c1c4848d0df62cf454281c3051a4cdc0358def2936522c63c402d80461b4c35a867907d2131ca60860302f20e0c2bc81a10072019401685fb0df60384243927b038604a4038861f0ebe32420e1ca850d6a0e3c1c48291218e2cf413f811881c317ec03286d30d6a0fa41c78383071215e407081290522327c863944d1a0d04a604b8087004204040c040e18cf20e3c1c18273190a122c12f8ae880e301240d082eb007205e40e482510afe0fa40d085790ed6161426285fb0046121c3448859102641243ac8c92805b008c36986791a62121c69886b50046131ca6085790b061bec016861f1aba14642848c28805b180c01184c72982300435a81790712068465b92fb1a1a3f2413e8b3c804701241f2802d0046) (ReplayFast.packedGroup 6 0x3cb2279c4e108560fa400a800d07ce13cc21784410c9207dc11882330da63cf430680330112143c7749155036638bc79982c7021a1e02287c42b09c21064279842f0882192411886d307d20f9c1158ee303ee17a42f087cd0fce197c791850f0d9e1bc47988f2f04fa097415944f387d20f9c27985128a6f405432f45139e2e037473a44f387d20f9c791842b0bd2178433283e7086a144c3788f1f0dd63c8436784e1083207dc118822b0da63b7c12e87e288331f0c21a84f308321c441f383e9085613843e08f3d07a214ea20cc7c3087613cc3ad83e70a6e34c42e284190f961c4a29bc42b0a6e1d6a3e5c3d11cf11f0e1f384f307d21d6c69687cb0b8a1f0c778841989c210ac00a800d011205ac0b685550ac6157c20c47c387ce13cc1f487c28f970f9c27983e90856138438887c11de21f0e1e88e748f8317a42f087c089e710bc223844109c210ac1f48015001a022c3e184f31e5a08cc77d44f3801a10ac00a84e10112111c217875b07d213cc3898d3f02d605b42e28e310aaa142c2b1841889e7003400a842b09c2022c1f482330dee346c27947c3885e111c22083d107d214ec74147c184661992344c4e104661a223adc68909c21d6c11987bd87ce1f023adc75b07a21ef23e0c7c1085e10ec79247c187d20f9c78d84471e711ef61f48e8907ce10bc73f475b87d20f9c98f475787ce0fb4897441987d20f9c4b5841912e51cde303944e8e270f9c389842f08763bd2389c3e907ce3bf42238ef08e230fa41f387111e32113478b4711887610d478e45378bd2178429b470184ba4aea36ec25d10911b5e1e5925489e7171427946d387d20f9c75c808e8d13003400a901309c1192621585e90bc21992275c01f001a0f9c1f68689023513861f383e909d6176421585e90bc2197c1f383e909d613842ec86f71b7d176621e845308923c62275c4e109d6176437b83e907ce1924368c42f087636f235ec40f12591a262d185188cfb17bc2f485e10be64d744ac867f12f913ae2f085e908560fa433e842f09d519f62f085e908560f9c1f48db90876197c6de46499b72180e2238dc28bb30fa41f38dbe89d7111c32f8dc283e30f2c0c840238b3a418c0f883e709d617642738943128e1ff446a83ad0c060e3c0118cef0dea09ba301c59d0b81176627581f10bde17a44a885d90b8a251c3618de08bb313ac0f88951128e171e2f785e90b8d13ae2f785e909c613a4275895d12aa16742e085c78d861adc67344eb8eda138c2f785e109d21aa427583e70d0a19fc47283ad0b3a17041c7802304dd17061f583ed0b76161a275ce9f19ca17120f8c4eb03e20fa466f8431085a14ec67141f18b8213ac2e283e9088214ec0f845c587d60fb42e285c70b0d170627583e9085e3a22275c4eb07d20f9c21a8e748a7710ac2f485e107d214ec74085371d1114ee217842b0bd217841f38e7f1cee14de37b865e8a2710ac2f485e10cbd143e1f483e71e2e111c7968f230856178488144e189c20fa41f3850e8a23112c9b9450f8a1e36e421a8dba8a1f11042178dc089c3112427044eb8a1e13ac1f385c50b8e33747cf450f87ce39da286c081121d13e62a8896889eb0f9c1f68ee689d70f9c73f44e187d20f9c227843d1e2d131628783fc8987181c3e543138626437225dc2ff04fa075225cc0630a6d054e0268152896b1b2c72e912703b11236300865082a7009c0a9821300f1122e30387c51ffe1a1c0d7876d058e1ca220cc4fd09ea477220ac16b1fc9100e1d191b687ef167497643e5873a1a042c78774862f0e8c97342f1894a3cda175c48906010af63028b7685070a0c71c852b1d0d0a0e29485271c7509961328e270a1238a2132c50d0a1639ea105ce910eba399a070c60701c107c60f88e8b08763a020f8c44d086a3a0a0f5c60104223d8a0bcc4a10c2e100c28985110dea1de443685c509d5045e33790690d5103ee01983fa81c3097410690308093464c016c02d0092008ca3981791f4203ec68e82e71aa21d7c3aa80e081f71d743b280e19aa618ec6a5404982f2008c310917f071e0e0c070802301f605e47d082e7232251cc301846308c21154024802308c2118c0f581791f4203ec17394730c061d9c08b875d0eca1e643778d5f18e24cdc324828283d705e430180231f4203ec8c882e703d63ab4274845508c2118ca39838307121d9c0248d27022d012665a8d1f18d2346ca2e86491a0a12d4105804883d715fc2bc81db8f4a172a0e2cd2b022f1d946b040fb82f2008c07d862122c215e42c1851d28aa3d7423184612316128c27281170ece1d7c3cc8d74822f52ec63840fb804603ec2308117266a347a08bc02301f61184a1f886881f705e401183830c4245fc1c780e1a55e14ea016c0fb004651cc01680e10c920724011947301c219243208647005a03ec301811682531d9469041178eca341468d91591a45038607d945d005b00b408b80230c4205e42bc858307c20382016c0fb0c9e045c0bc802322fe51cc31083e70ed61da42bf85830a8a3d748c5802d209e192437191510a7a04a4548854b152d04a62bf80230c42045c2a2858328e600b4324853d02f245fc7ae80fb0c9e462c3b583e70ed2413c8a886e3008e04a40e28c4903b6086469183e122c235ac2868cc083b7008c31081170a8a51cc016864901f604a425b87591a8d)) (q (ReplayFast.packedGroup 6 0xfb40ca889f0d1e04342d187290a411a3e4b5851312fa1c6c2c9846b068a479c15b891d0a96497c4b945138a1a11a41d881950b7a227c4b98f6d0a9625aa286c51308d2143434785130e261e4c49b84f50b7a25ca389c5130d1e006c388c5a9076248343c186698d3e4ba2289c5130a1914de1a28717072e19a2289c53712fa144c49b839708d6007c00a800d00361c5c1a28f7512ae1654334c7e923ce21ec1bb930a8a6f498c289c5ef0bd217842f985130eae1d6c9b087110cd20e8c966914b0a6d19a646083a30bd20054006889f010e01d463181f9053a365c480866921ed1c462f0800d0e221d5c0e588c1002a1ef49668713113d1ef6487897d0bc217cc4b5872f0e3639523adc757054623023abc7110a26243c4be85e90bc217cc1ac87490e523f1c48e4713810e01d46ca45138e22243c1d183d70782144c199891c8e234c0c8d38537923a25ac4be85e90bc217cc39385368da71c544b5468f8d1e25e435ec2ab11c11a3e4bc89630d1e4e4426a8f7509e23a32344c7930d3e48b2334c2450625199634f92f48c931e641ee45c787621ca227ac3b909e90856006801b22a61e4c10a80b288d711ac44f80f707ce0fb42e382c701f225ac2d185210bc217cc91b87288b8f243c981846b113e25ac07c81590a1917161d881848b83168c29045378e921c543344513858e17842f9897d0e521c5c73744f587264fa49f544f38f42066a275ceb1040636920e8d1b703a22402270c97d0bc217cc48787290e2e0ccc788446b87ce0fb4235923f12d511ae1f483ed08d616f4998446b8a9625ca234c7670b523e7a20cc397274d0fae3a3946e866b136c2e142f189d2418a011c59d20c6167401183350dee4bb2011c53707d62604011896505e225442f785e90d860cd41f483e708d211ac20c84e30d76257448287fd11ca1384450819512760f2c9548ebf1d763f22270c59d07d20fb47cb8fe9122625b48e9886f1f0216ec99891d112ea46cc490446987d60bc44a8833508ce41e220cc3eb1302008c17889510bde17a436183e907ce11ac20c80d709c10fae2f785e90d860cd4178907907d6254c4b384670d6e11a427080d70b8e144a270cc750b8911a6751841981ae37621f5c5ef0bc210643549079066a0bc401183eb128e2554233867f08d2171406b8dd488d319fc06b8c7287d716742dd85ef0bc2106435490790bd21b0c1f583ed0b96161c275802d071e1adc6b1826f09e5106683c85e9066a1784271865e866b14dc19a841909c10cd627a84190bde17841f483e708de11a427185370d520cd41588929127e19fc49685ef0bd21b0c35b8f611ac6171219ac93b12ca25744c0859507ce0fb43fe802311ca065445091d1247e48ec042859d075a24844b689131186060419a82b71aa914de2cd87670b81144e2e28ea289eb10641fb879109c20fa41f384e908d1138617885e107d20fac2f983ed124a254c01181950b76225c7c7942f2476167448c874b129a242c39485870e7e1c5c6b944198832405420c83df05e213842cc87a520c513ce279895d0d0a2392279c67f0d022362270c7950832138427583d707121712275c3830b8913862f785e10d520bc41f485f307ce11a44a88953128619fc831859712921c9c38a8f050dc63d6a20cc3e9003e005400683e7083211bc270808706b24aa420a85b9285d13860b592a888330bc420c92ef255225340b4854b0eae252220cc2f10bd200542f9889708321384459807509d6469c87b89190e921cf46d58dd089d7138417888970bc217cc1b6856107822524915872909e913862f485e1002a17cc1af835921b616741d1818109d61ca490e922b219a0f0c7f7823888330054006808885e3138420c842b0bd2178417886890a6d0bc6178842f07ce10ec27984e11a6217143de44e189c2158c2b3889e89c3158c20c855f259a25aa20cc4190a260bc420c864908320bc433284e108560fa400a800d07da14fc04481670eae157c49746658b72192635e89328a771b3c32f43fd894a1ab2178c4e105e210ac2f085e90cca08ac11881f709e6197c37686f30dee1b3c1fe841907d20f9c75e8f291e823b8412e870104fa1f921fec4f305e210ac2f485e107d20f9c32f86f71e350bc620c84f307ce0fa41788d2d07fa158c49b85c51e350ff617883e907ce0034215801509c202240458f1906ca1d9438942f189c210ac00a800d01120fa42238d3f0bd2178400a800d0a763bf417881f7041a080476091871dc90bc61f4844705e23b04223841909c210ac2f0800d07fa0734324916911a20fa4006801b125202cc0528dfa8c93003400a808b073e3ee21fec00d002a10ac270808b07fa15661d08fb88a1f0f0c82043fd87d2111c1fe86491bf50ff6058841907ce0fb449483f1247e24ba178c3e9088e13cc20c83fd0da637ec17880b112520fc47f4892e85e30fa4006801b05e223421fec3e9088e14ec77e850f1dca0034279801b0e220ff412882f184ba0bc405943fd801a00cc30683e9088e34fc00d92bb0fa2204c1ef85c50eb62384059855909020ff23adc5e9002a3afc9da8fee8e230fa46fd86d387d219260698e828a77111c270842b07d20054006816d1c62142c04584e102da10641b2892f0eae144e2b189368a1f073c0d484e108560054006832d046e022a279c3e909e61c4421784470882) (q (ReplayFast.packedGroup 6 0xfac0e28d49005a340c17f81f91a2d0fae0ff8d61038a01c42bf858307d606f483284ba87d707142bf85830a7a35dc29583eb03fe35840e28d4900e21b1466a8d7707120e3421e82ff18f6345c1958233060a2982362c3eb03fe35840e28d4900e23aec68b873d1d9a1f5c7ff843d107631ea295c1ff1ac21494a3784bb8ed218ec3a343eb897614941f58d17295651ba1f5c1ff1ac212ec2958d6f0c7214943b483ea8a5714ac35a81cf071e0e2414694b28a57003435a81cf03fe35840e28d490ed60e3c3b48389051a09f480088f10d6e39b459944bb83fe35840e28d4900e212ec2958d6f0c5e14c441090f50be641dc68b45f98d7629ca2f9c57f0b0617ca298d053082e345c02d8ebb19a914ae00684bb03fe35840e28d4900e200b4681876b0ed215fc3b385830c7214ac4588a7b215617dc6ba85f90c2634ec298881920a6345c2f9cebb250e151a298c0331fae3ffc07d871b036514ae31c876b045208cc68b8c7b0c6e0174829882121ea075c13c80db0d8a1bb46ab44bb83fe35840e28d4900e229dc11482331a2e31ec31b805d20a6208487a81d71d9e35bc06d82a11aae1bb460c41ff897601c49438d17038a35240ff8d6f087600b46818601251907fe0e28d490ed215fc2c181ff1a2e3e4425d41ff897600b468181ff087617ca1ecc73d157d0c7e8b28190838b07146bb857f07120e342c1831f1a760f6466a85410a56109c68b832b060a2eb422384491ac2048463d43d9838a35dc3ac915f1ac10c7e0e2831f0c7a0f6225dc7591aed0f661ec8d76863f07146bb831f07b31d646b0431f8ed61da430990591fe907162bf838910be063a038c0711a5607140de84ba80e307141ec81a3063e352465b8d2b005a340c0388c7b0426009c30886131aea34ec8aa87d110261dea18fc00d07b2068c0388d2b005a340c3b5838f0ed20e0c1c6831f1ac218fc2fb86110c26183c9d98d75123635a413782cb04ba2ad218fc40d07b21da42bf8389071a160c18f8f9106490c7e1ec831f28c10f6617c8d2b005a340c0388c7b04260e241c68d1706460c8442f8d491d9a1f74194926880e334ac0168d03071e15fc1c4838d0b060834038805f00c601940308cad0516345c6a48cd5064209ec17e88311aee151c2988b1680e301c468b8f890ed215fc2c183d91f2214f21ecc4291a561d4425d42ff801a068c3b58769087610bc6b08d3b0c7e184c2fb4071805a340c695820d00e2335417f8d492282371c3eb8fff10750bfe1c4838d039e0c846d08cd5039e00b46818d2b041a15fc2c18d770a8214ac7db823722d501c6695807110be12ea038cd2b00e21f5c7ff81cf005a340c106838307120f641c78d490f960bfc6b7828d04fa20ec58e83d119dd20ee0168d03086a10ec2178d571ac234ec8bd9283192a06c46b44831805a1da451d93b926011f2e69584bb8eba35da17fc02d1a06083432086570c8210d421d842f1aae358484f8d3a80e300b4681820d0ed601c46a4805d23423b3c82e82791ade51d46bb4071805a340c106885f1aee18d417f84bb03aa01c46b7471f806e01840b380888be7190432b45e9805a340c2f4820d1a5517a60fb802d1a06083c0fc8c7b0972345a28ec4d31ee106160c2851b0a3a010430e849d080d122e12e848a8bc30e2c1c082ec8b8f36bc6d984371b6113e66cd94130f0911a623484f9151e154c54644f98aba153454a4469931226342a4898a87d32fb489a43e7801a186c94442678572008e0858878801b099c0064015879204cc1ab9104801b0054011800d07d213e2133d303002a17842f98f6d0b8e0f9a00ac5e9002a1c7c13340158f9617842f980150e5216f4234481187262042416c5311aed20461a183d28f6b084c3da47e5841e31d23f1c573265d1f361e18fc8866b16c419a47cba606099a3e1ceab041a08440fc8eda89f3156c27c47c182d6150a3dec3a327391e061ac92148eb711dc389c3bf0d7602dc1ba4509805a33d42848cfe8da700b412e808e89bb0e3c26e46bd886e11446dc467d9f7a408a2f7c7910f064cf22f4c02300191706016826c87db3c0c77984311df50f9e1f383ed021a1702289c3bd2035143612e8fcc89c317fc01982111e991376016826e88d700b41c7838304dd0dee21f8dba858b13242e142678aca156c44c42158d3a48320e8c65d0111007e05b93f480373b640fc8eee802b15942a8889a801b144c49b800d0336005410a8bd6802b00542f48513126e0e8c369800d06f646dc7f7891d259a25ac4be83df0eb60d9438a81d11181003628989370da64b344b5800d0f2625f438a850d0eb60e8c23585e90be6452c48e87490e7a38d406b810b1bb605b4270400d8a2624dc36992cd12d617bc2f0801f002a003400d89790d7a255c26e826712fa1d6c354867d0e25099e28989370da64b344b583a30bd2007c2f9801b0ece16a45eb829325d2243c3c087190f0a452c133891d0e920b1439e833307220f5478846bd92f23dd435e46d38da625ac2b0889e8da71b4c3ad871f8b461c7a3adc5e10be61d5e39493030e4d1c4e38a84f11e951b4e44f84690b7a155c4b9468f805a461a289c5130d1e243c1e6850d08d617842f981952606227c149810b0f3a1c9c71b45138da6144c4be43e987d216f409a925f28551b4e347890f26061b4a347c513058e14342f085f307ce) (ReplayFast.packedGroup 6 0x3e2462e802d071e0e2411c828b2546319a0e1c02d063e070c67d431f84ba096c64642ff8f921b2c17f8d0b034632dc30e831e85ff013ca4e4297838e00b43b587690ece186487f86ab0d621b9c83e8239022e0a5c63780cf19110a5e1c78389051a0bfc102829685ff00b46338cf11a2250c46404297805a0a5c17f8c65019e31fa17fc25b14ad0a5e5188a2b08a209f463a4117822e352a0e3c02d071e0e0c13690ff09b9045e06d8c7081fb0e3c1c49109051a192c7b740fb837a03ec6a580dd19c503ee07e8071005a1dac3b381c7011e34bc019860d0422045c6a786270db20a5ca3c8e0f09c221342408fd71ffe1ac407d81b30c2e141c60a8d50852f00b404782111a5e00cc12888391ffe2134a3c8e0e822f34bc016808f0ed61d9c373829718de112c08b82510d5e44049c2848104f235448ae880b0d96456c17f411788961b9c016808f00661dac3b38fcd107212043e481170d521b2c13c861722b60c7e6a882ff8ea60bfa14bc2970ed60e243b386c9063e178c938887d0d5244241288481227e3f3214bc02d071e16141c185790ece0fd20e3c0fd00e200b41c78585070615e43b386e30e6a110c0e382970dce253c18f83f5895e4a4a18fc31f0baa0fae0068035071a160c04b909301110c7e02f85d4852f0a5c06e8ce6852f00b414b831f040a33c487c87591a010c7e31384430dc600b418f875f19fd0c7e01687690ece185c39387290a0e0ba48588cb0852f189c22186e30ed615fc1c4876704220bac270848d090221347ff92bb04a21ac430b831f0bfe00cc7ff81b31fae03ec38c8c90843b087463a41c780e206f407e873508861b8c3b581c701b6087481c8c74843b00b46328211006617fc3b587670c4e383c270884d09023f5c7ff80fb257606cc12886b10c2e1c6463b41c7805a08e40e380db18cd071e22186e3071e0e241028a790dce0a3451f827d082103f63a085790b0a12b40de802d038e0874311829707d603f400683eb0dbe00b43b58769090e110c60081ff12821bec67f85f70c821d4c68043eb801a00b41c7838304de1dac3b48cf91a96097424386e115ae2ba446b842d0df643c42fb4297801a15e42c284ad005a0e3c1c1826f0ed61da431285f7052e33e46a5825d090e235a14bc1a30c5a51e46858487128108760de81c70af21614256802d071e0e0c137821d052e18a4316947905fe121c56b825d1a024a1c67842ff9aa64a1c685421d805a0e3c1c1826f037a15fc1c48cf91a96097424386e115ae2ba421686fb043a34fa14bc5790b0a12b4016838f070609bca3c86df0c0a00b40ff808f090e2b5c151802d0ece19447a6884d00623f5c65883f505d2141c39541ff8dbe1814019825d24e9071e01687671a9a33ec6ac86e3006618341088443038e07fc833884d1fae3ffc07d81b30a0e4afa0ffc6290c5a038c9438d0e838f00346ac802d0ed61da43118d65038e189431685f70346343a0e3c02d19f618340199067109a3f5c7ff80fb0e3206ca0dec57f071206f475d818e8387097c63f41bd80e21dac1c78389037a07fc0e190d3038d07fe31e91090dd640b20e1c63d052e4a648558457084a0e3c1c4828d005a0e0c13781ff05fe070c224844118dd070e1f5840f04ba070ca598d0e881f160c2bc8519005a33c4284827d16590fae2c185790a3228c456d81c30a110bfe016838f070609bc67e87e518ea353c295844f14610a5e016876b071e0e0c2bf83890af21d9c11983eb051a09bc17f8c751a9e358c295844f0dc2234c14b8ae085ff103c016808f1a16353412e827d0daa0bfa207c02d0db6036c6338c6518e609f412e82ff955e232414bc65b27bd07fe69780db18d5070e0fc820f18cd06f6038876b05fe01c40de81ff052e08cc3b385790afe0e0c1c7876b005a0fac0e18389051a160c29e832d09761e6c293853123460d7c1b2840e838700b41c7838304de160c2bf853d18ea070c295843d15b914c629886bb0d6e2d42298cb410d7230fa207c40f0a6209f4a694531936a2c4c9f78b048a4f52dca448b2a897700342c1857f0a7a1dac3b486f70caa196ca5f85f71296251447886bb03850a5e2c1857f0a7a00b41c783830712199c37586f10dee0a3413782971a1634546888435096e149c603429789760a5c295827d147e290c2078a468a5700b467e825d1ac50a5e01681f9052e023c6808527086a2cba25dc02d097607e467e8d010a4e09f455544bb946628c42078a3483ff06f4016838f07060e2467b8d091a8e18d40ff802d19ee1dac1c783830afe15e43b381f7046631b4013804f07d63504303825d20621f2436581d71d9e09e46a186eb21c90fae30786f10f321aac354826d094a172217fc6eb20bd07fe33386eb0de207e41468d4304de350413e825d145506f60de81c5863210a2038c02d1a0607146a481ff1ac20fac2f48cc705fe34ec306842f1c3a202c72e80711a2e017482990d10a4a12ec6bb407180e207146a481ff1ac20fac2f48cc7005a340c17f8d3b0c1a10bc70e880b1cba14ac63d850b0b0615e428d8ebb0be643e466a882d181d14ae0168d0303fa3b2c68b92871aed0bfe00681c51a9207fc6b083eb03ee01c430991231aee18cc2f48cc7005a340c3b587690afe160c29e852705fe14c44a5881d0bee429431f8d1703fa017463d803b10a63354182886285ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45e0748167006e43f207dcf8900e30234327800100e200b41c78383071a072408b823b025203ec0f782cd038a114c6328c77088e31ac30e8f8b02f209dc1768c5f18e6316c13a82c904c228b2166c45318d107be2298c66838b00b41c683830e1e0bbc327823b03920e242298c65059610ec0e28c6d10be0c8463082fd149d04a60468001005a045c3b3807107060e241c6945d287e07bc0948d2683df3e2c176908e82531b3c3b2945d005a33cc6348d051a321804241862d009e4af40ff82791a464acc09441bd807a460a08bc08d0c9e0004016838307120e340e48237022e10a416a82ed037a515c66b8cd919b632bc42f82c9064649f467641bd800200b4046864f046e045c21482d500c20e241c183d703920b3c0de83d103dd06f6016838d07060bb41c485790ece160c52e8a5106460b340de42cf870600b41c6800105da0e241eb808d05fe0b3c52842ff867207be226844703de460468e411787120004016808d0c9e08dc0e4857f022e00040168383071a0bb452982cf837a1da42bc87670b061ca4395861d0a350b36395908f0a35087666d82cb19d1071663c802d18ca31a41c4838d18ce0c8c0fd927c811b01c400081c5011907bea2f8d18838f0a9c54f41c587120e0c1eb857f0af21d9c3cd90810dee17220dec02d037a33cc67f82cd196106f681f82cb059e32d20a7c60f01fb1bc4355408d80024ac40a7802d011a08dc2bf838901fa059c0c740fd806e018c044408d829e00b467c8d1f041a15fc1c480fd1a6202340de8a530592045c65e41bd829e00b41c1857f07120e34176811785aa063a07ec02d19f2347c1068383071a03f46e6811681fb00b467c82cb059235747c58cbc811b02342178d3e811b053c0168cf91a3e08341c18389071a023407e82c9197a0b546678f8919c60f5c6868321290d0236032802d19f2347c106838307120e34176803705aa02346678fad1f12338c68681ef290d03f60168cf91a3e08343b48389071a3e2407e8d0d1a3e0e241c68d5f064649f208bc02d19f2071c516825d04b6045a0a7c14f005a33e411f8d1f041a0e0c1c494bd19c60f5c1e88a64829f0e241c681bd1f12053c19141bd805a08fc28f814f1abe1d7468f414f8ed20e241c680fd90be191c1908748800306f400080fd1a7e23b4638857f0712053c3fb805f005a33e404893c1011207dc1138c8b000e00ec686825b1a6218dc02e8ed281fb00040de88ed18e203f40a7cca50192338a07ec57f0b060bdc32390df0a8205ac07e82fe822f322c87f8d58800300040de8071005a1d9c10e811700e608e4229814f0dde1e643d284ee829f0a5c1c78389051a28fc0a785f91a21053e13e94c6822f071403881bd000208742098117071e0e241468297005a0e0c633823918ea1b6413e8a4b0dea09bc2088a2a822f15fc2c1814f022e05aca3d411780ca0e0c2bc811685ff01947b341c580e2000417f8319043a1d6421d87690afe160c6368d47038a3efc8328da2838b0f64684838f0afe0e242c1828d1a8609f40e2874b0ace264c0b5853e87b300b467b876704ba096c6a08c870dea4f3a18cc1c71c7d0bfe10e8297000201c42bf838905fe0c641f583d919b2063c030816b278252321f5c57f0712337c0c7806102d64f040698c8687b31cf410e829729010c666338c6d0e761cf482642ff852e00b417f8c6718ca31e463686010cae4a34a4742ff852e00b417f831907b218042ff85fb19ea4a0c67d4319805a1da42bf838919e2063c030816b06324f047df8c81223234421ecc02d0b0a15fc2bc858307b242fc32b928d0c8233f21ecc7690afe0e241ec818f00c205ac18c93c11f7e321c88c8d4287b315fc1c48657251a17ac320818f032201840b583eb0112323c00392b91e1d0bfe016876b071e16141c1857f071215e43b38d151a02351c02e8601031e21cc030816b1ada4f0404486ef1f8609b401d933909dd0a5e0168211040a33c210ec2971f120bfca5c928718f200b4632857f0712063c0c88315229e31d436c911918b60f6410e90ff18d50f66016838f070609bc20883d885ff035c94382fe852f15fc1c48297031d0bfe3ac8cec852f089c08cc16b0121045e9e0818281f7114c47940d1a27e52ba047c21103f23432000c0010afe0e2404780610bf9023e03880fb000200ec04780890afe15e41b2947e811f00ec045400181f6071c0de8071005a0a5c20780d10002023c7688cf919f6319467b845115c217ec10d8f6314621bec42582391cba19ec17f8c98800300b408b9043042218045188239023221344258fff1cba20e4000802718de31b46e990af28da31d208cc2110232353469e86df03c318ac246411984221b8c0f5848d0e724a1c6a340d1881e071c3b587670c3243fc35586b10dce03446a5811918e1034600680d10d9e00b43b490430422234c5188ad90d1a08e431281e1091a2a9442686bb1ffe463464740d1805a0342207c02d081e43fc22b80d1811e31940688c7e88af096c52b8c88881f0c7c06d841085ff1dac32282890d990a5e07d81bd00e20a5c17f840f082300b4632825d18e5103e03881bd01f60a5c17f80db063f1b4c6a642ff881a00b408b831f011e31bc108802705fe20e218fc117005a071c14b80db18ca0844371831f22121bec51c83f59f1208e218fc117005a071c06d8c650422) (ReplayFast.packedGroup 6 0x11dc8bb40a5832a02360fd808d034e068c191925f21b1023604682610e1e07ec0d083c128760752046c51504c21c3c0fd81ad014a002c00e81a100320b1c30580850eae02cc2d382ef011a0df41ad811b07fe470a046c1a10e1e02340d181a706460c843ac8fb50a6a14e42d3870f070605ec253926d04ca1c5c4b742ef83f60bba3acc76710850bbe0d381a305dd1d5e6f182cb1bcd182e28a81fb0346002c00981a725b6022228ac1ad03f64dba130c3c904c10d6e005801922ce02ca164ce03019a396a130c261034607ec0d383230bc617d416487670ead0b262f1800b034a004c0d380190a560e441d8909084c307ec052800b034a004c0d381a1003237ac7378ce91caa1f942f483c9072205ec71482c903ab075446541fb835a07dc05285e30bea0be41aa835904c207ec1ad872924be0f240d08e55001600640d28ce9034e0e440bd8e29005e02cc28a938f272914560d18e5f0342395424085f10bd6178c0d28013051a3f847428ecd0fae3f5c7ff87371d3612a425286ab0dca39ec747902b1d2d07ee0fd835b8ece0ec41e48fb483f706b41aa8359068207541ac81fa84c3178c2fa8bd70e5237ac130834191961c5c47342618bc617d43948deb03aa07ee38b82a7127907be4498717114507561538908835b02940ea81ef114a06b415688ce83df22940f787590016006405988a50346004c0d08e4b242a4e0446791690682232a0eac2a303aa48549e541ef834606846f18de503f6379a0eac2a3279606b62f181a30016069400985f5034e06841e083a306b60d4c1c880870ece335c66c8c630e5207f467488a90e2e2312052c1d5035a029405181ef06fa0a6496988f483df07540d6826103de15e43ef426181463f3c0f7c2a7053223ba0eac3c7035a068c0d281a1105e0a34a0386e901aa4a6a0d6c7cb114a06b41aa83591196233c92f84f511b906b61e481d51192068c1308e590342393466d87cb114a178c0d382f906460c847da81ad0f923ffc365884d1d9a399442f81ef0542238a0f7c42b0d9e19740f78e68835b00ac0d881ad206239ac163860b229239ba0eac1a104c2393401581a31cb2336c3e588a50be217ac2f185f5034e0be413c83c725c610a419181d50fae3ffc0d890311cd6182c737877d0a2a1aaa0eacecd03aa399431680cf10be39a422f8d988a2b068c0d293f70dca0a32177c3c921b20c8a130c32d105a09843e588a5111e0cb405185e30bea069c0d0883b07820d24465839f242e0bb41778515030520ee447834f119d098613081a1105f097c12d8e5284c320bc1e48261019e068412d8d9484c317c42f1800b00260224043883b04c21aac421c3b11f6920ee196883a84c317c42f181a10ece335c355826119c920ee32e93f69063245438c896e905f0cb4416c1a3034e4b6a40ec71512191f961e087df87463ed23e5c2a3014607dc0d1800b034a004c0d08e51055a0a7415788cf1192238c1e49111051a021c3768d788eb3068c0d08e4d03f239621f3c3c7048a0a441d68391057e0b041f380a701560082265c4cb23b118f631e8e2c8ea70774806475189be134c50943eb85220fac14547418da236e239cc291269e115a26ec02d071e137413686e7081d1a461e5908a8d1b093434845538ea61a3439c8bcb0ea61f2c42387af0aa62e940cc83b90e8227844088b6326322f142c5883f10e21d4458d82570cf21d623a0c7cb107e21c43a987408f972f0439c8bcb0aa62e940cc87530a3a163c3464741a4462d8c5eb92430e811d663a98553174a0a9c56283ad1f611d063a08bce8ea71ce45e58553174a06643a88b1b17820f2c05187391796154c5d284d3054e2b141d68f75048a2eec278858d19c23a4c28e8391107e20948f286790f3e16a491b82df0f091d462a9829f17491d1e1e586628e73154c5d2859d123e16ec2e587390f351d068e98bc48e7319041e5829f16351c9e05191cc8aa7247c2a986c58746167440b86c503011b56055882f02f9154e5e586d513c20f141d1891f0e4e2f1439a85bd0aa62f2239ac19127461042393c6d50aba278236ac3a31eda4bbc5e2854917911506281813f0a811b4e00b80110bd11b16954865525e51ae61d885a9022a493a358c6a7260d1a365eb8bce87cf09141458fb107ce09b2338c5bb1065198e2dd908b001a063a32dc2031d9d195e034919c8cab025c01e800c8c9f06441be81828c83166c2dd83b10302205c928908b031e025c0064071829a01c231ac06b0845032e7488e0b018e3672061c0cb018518ce1cb91c11f321062314c60f0cc5188e0208d9b081618743c245fd8ce2026c23f45f98dce23f2006c00d1f050c5e00683168bef003485e45f3801a50b22f4c00d2749175600692608b430034922453d801a486a295c00d2645147e00685a08a3700349bd4509801a4ca225dc00d1d6512be0068c56895b00348a64483801a46fa22bc00d262510a60069144882700349b34411801a4b9a207c00d23ad0fae006928887b300348f8438d801a481218cc00d25850516006814485ff00347b542cf801a1a32166c00d1fcd09d6006906084770034812421d801a17da010c00d004107be316848c83931e640cd41c580ca1f7a0bcc04322d904a6825919881f7240c15888ee811b087466b4071804e013403c400180e2023400080fb0ed215fc2c18f9128b9)) (q (ReplayFast.packedGroup 6 0x3fa420583cb24aa3ed41468fe109ba340c68b8d3b0c121ba40688d490c1a51446b0432187960c821d9c3cf0ee221d43f687a48643002c00e8fb509ba35d2164d1b707861374370427b8f2e41c2135c3210119053e07d808d04d609e42f885eb0346004c00c80bf0d9a053a135c26b04f607541d694270dea41e43ce427b84f20a7c355426b8742509c08880dd078a068c3ef83dd0dce1bd46a7827d1a15023e91387e507820f741eb87970de20d640479435117d04460ea832081f702341e880fb03aa04420a7c14f1c4209ec77641118742509c33c81a5034209b405180b1022209ac48388e911ea0e6c2ca877510ee209c90488f684d709ac1e085f10bc60b24354426b8be2178c354867904d6241c47488f511d60e6c2ca877510de3e04a0f827f8f2e47e447f41118be2178c1d09427034a068413680b10d52469c088826b878a0b22088c8eb0bd617d43a4873d078a33b43ef40fb811a19a41e8808d04d609fc1be83b301f6068433c81a30016004c34f86a1053e241c47a83970b2a1dd4156887b114e1ebc1e9832d046a4fdc32e834501120444474427f8cf203ec350827f075a0b2213fc1a7034a0bd447a827f075a0e4207dc29f01f50bd63b3941884ff00041dc829f120e0e5c2ca82ad0eea229c43d865d0f5e4da49fb426b87a202342f885e311de1a0413582f503aa24f405889270d5209fc164cfb503463364677827d0dce160a13fc00b00262254477829d115a135c044859500320ecc05f81a304fe24d427482c904f609f470686e71c1109fe26d901b04fa09fc0a786f51c210bd60ea826b014619e449e80b1124e165417a4681811a06940d0826d075a0232334c3ad284d0bd617a8877104e482449542f5834e06843ba876f07361c3c17a89088bdf0eb413645398dc211ac0d187cd0dce100a26bc1a3034208e432e86f30de2248c03b84d71b9d0f4604685f10bd6178c0d181a50bea069c0d081d5075a509c13680b10d520f2c14684290dce33ba177cd87100102961b18110811b03f42f780fd119e4e3c04680a5119a0f4407e88cf079606540cc888f11be48ec92a85151196237408e82b726e9029607e88cf034e505c0ca888e811b0f4404680fd119e0bbc4478539014a233229cc2ef01fa0be41b5853911920be42f885eb034617d43a4873d1cc209f43668ea08a730be42f5800b034a004c2fa80190e921cf41e58ced0a550bbe1b180fd119e4e3c1e582ee811b17ac2fa808d0e924a1446643d181fa233c1e88339011a2332169c0591d9e3a848548e9483ab1d641e485390ea61d640ea890905a622041e588ef239224aa0eac5390ea6075449a829326064b92169c7eb0cd21c3c3a986810a72245c15b923701ee1d5c7ba88cf07320ccc1694757876216a400c87568cd30ec42d480190f0a1a043f886688d031d4c29c86808f4b0cbc15b90368ea71d6414f82b10ea60f2c481475387621d643a983cb271d1d5e99e87538d3e509a332c3af0cc91b861e187568d5723bc15089388bdf4f5415682a3119d075600c859b076207548ea85ee83ab1d641e581d5053e0ac4481468381ae376a0eac1d50f2a1e4434041d5a83e0ec45eb81d50d031d6449c82a1079623ba29cc7670a7107563c881d48c170d8408845c5a3f61ffa2c2c1471ea5160e0d281a719ce0e42176c3550ea504460d381a105da044497f425f84be09746f141fb83f60ddca014519856e500a275c25b04110d062c793a0863f21c491942ef834606949c782a7051a232c35a88db072616dc1dc8faf27d50a5e2d485c483870bbc49c82ab119d053e13f827d1c2503f61e285e3001617d400c87df0ece15e41c1858501fa1ca414b831f07ba1e6400086cf029e13ac1a081c309c202ca1a0c0fd0fbe1d9c2f185f50e520a5c1c183dd063e1e64367814f09d600042c285790b064df437a8341204d1386272932086834df42548518829f000421587670be2068c0d08cff1a26096c12e8c911aca4df40a784810952357469b862d09c10c7e3ef838307ba0a5c07e85e30fbe1d9c2f8879700021aac215860b0d060d043d2897f0dc20c7a305c5e30bea1d9c3948d650556182a1a0c5e30bea1d9c39481a10d02182c12e8cfe852f03f42f185f50fbe1d9c39485f111ce0d040008d7508560a5c3cb86ab11c6359433f86e111ae1e946a84297834203f42f185f50fbe1d9c394834119fe068c68981f9114a239c6ba80011196237c3cc858f0b6219743f493f710de0d647c091af119903f67bf87df07060f5c3e58353052e1f7c2fa85eb0e92178c33081a3034203f468b81f91a0503f63b385f10bc6068c0d281a10dd603f4146881d19fa33c4680827d0e7a23aa40ec1a303f23454687873d04ba23323e5c81d0f961f7a40ec35f27ed1f2e04791a70bd617d43a488ab0e7a0a5ca2e8d5e852f0d8498187ca811f068c0d08297011e33e23e5c8bb0ac2223200dc1a30342006a341c7cb12fe1a0c4af47cb8d0a1a044ad477d84ba3b62275c8310e2e20720b0c16109d51d5e0d281a707420e42305c9110e2e25fa29cc3c5074a3ed20b0c20f03f236a20acc15902c2058c6c545358706060228ac5bb00260064877818f079602fa1adc3ad01650c8e08e9374864317c42f18f75075a1aa4a1342ef854e0ac44714261877207ee8e98f9910210756005801923aa1e0c05941ad8b22) (ReplayFast.packedGroup 6 0x6bc74384051d22118c13b8188835f009474c84590cd208b49ac4187818a3672012c0251c16061c748917b031303046f64187804a05760668e0a804b009402f8d9d0233046404a4025a0063a1c0d78e57036636742a08e61040638ac0ae8025009e4a74181843d1c76149403c87b10d9613747508203009e01e43d886cb234209e40c48187252a011c0ec822f02ee44b20ecc6cb234209e43e79267074e455c9bf93fa8367011c1188465271906be0138e61035e3a448bd84611bda033c6ce822b00764e320d7c0271cc2443c320408b9ce21d84752402b82ce38aa013c08b1cfa009c6ce802b1d0e06cc70592971d4206bc74892c91d3200ec2268694836706bc0668e90835f009c6ce802b1d0e022c73e92c91d3218040fc83b325063a84071827d0db2097433681b31c16429c3eb87d90f8a3ffc3f391070d0e1cdc0d782b30b2a00bc29b41b3804e36740158e8707663a840458e7d2506038c33692c91d321b6401d845900ca07e40d481cf271a0bdc11b808921be179c2ed816d02d615142038e3b09fa0b4c42a848b0fad022e04581d91d21022e0d98e0b004e36740158e8703f2022c75091090856117c1758e991bda18b43719164811706cc70580271b3a00ac74381f90c621b6c11982eb1bda00d48b28e9908be022a119c02b1d0e009c6ce80650856110c7fd8e9883b306cc7058033004e36740158e8703f2434c1d98e991d42076441c8fff109a111c70741d984a2097412d80e31bda129485641b380563a1c0138d9d00ca01540668e9107663a847fe92bd1d3106b61d98ea080bb3a4486981b0804f009c0d68e98804f009c73e860d009e00ac743862d089607fc02e887301b6038c13c8ea10d8e3a42013c04f00563a1c0fc81ad1d3218b40138ecf214e3a84705910908aa0252013c0270fae1b2c7ff852f231a1cdc2158ded21fe038a0d8c0c51c1506b60158e87018a382c869809581b63a4202ec1f90c5a112c8ad86cb0a5d00ae04a802b00ba367421c84331d2239f408cd17b05350176015805d085e39f202ec02b00ba10d4748405d812a184c015842b00ba07e4941917b01c637b40d887c90d963b3c7af8ea08057025431b805d03f206a40d98d9d00563a4423381191cfa4a0c8bd80e304e237b412f81b10f921b2c76781d71d420a843768ae0823302540d98d9d00563a44233840d03f206b40ec8e71046604620d9c0db1d2206cc14dc0cf1bd906ce013809503f245ec73e860d03661f2440580c50e6e40c48ae8e0b01c609442408680836718dc02e86cb1d9e075c75082792541025674c84b50366367406d80cf012a3a420d9ce990c0212d4946863703f233ac0158e910366463414d87c90fa21b7c3658e5d1026038c8538ec920a64a0c2d98e7d06024b1c2478485099613dc3fc44b588763a620d9ce99087602566f686010c6e01740fc8ceb03663674013852f0d9620348ad8e0b04f2025c05f80671c7612d404a80788a5f009c30087c9109640c415586508367180431b81f905961f24405884b0ca21b3c36f80e31d524a0c73e803325764b1c0d982510a0e1c647dd8ea485971b2c79d90a71c1500ae31b81f91f56382c0158e990c023d8c296884b1e7637b2015c1f91f56382c02f802b1bda00d479d87c91016460c73e846521fe45bc07182330c0e1cdc12e8e71005e06bc71582cb1f163a92015c1f922b23a8431b805d0352028c175825b1cfa1194297802b0f921b2c0eb8279252a09c457086eb1d5100ae01586390e6e45c40718ea50dca3e32297c6370a5a3a6431c81f905d639f4309853a8a5b1b8c14d41d98d4618dc02e81170fae20640ec94d120a5022e0fc8425035a018404580890466059c3518e70835b3a1c0fc81ad0466094e2a1828314ed06b671d860d03f233ac738812720ae0bf43eb904d1fae3ffc296852f258e45743808253099a06b2351c1231c551a5603281a9039e4b2422c8e99011602243008873046e05ac02c8e3a8d031bcc84192510d5d19ee3b08e708cd31d94738465b82ba055471586551c75190606d8d9c89c7138c7c2460b876250da304c2e71c6517f622488668be7002400281488537084414d459f84e23e8425843eb878e0e2c16083ea89c3167c2704179805a05e2262c031098917c621e86d08a23110c28845eb870a4d6a2c1c33127dd150601691788a7300b48b644dd809e196a12cc03704b1135e2de854089731d64320448380121b4a209c2270971101621b867a87bb1694351414f870e053a1e8c02d0fb50f3e24f85fc87831a5498843b388ba442a04ac1f9012905461998150871f4e8c7d1430f878e0c3a190d16909050b2683a872284ff16d48dd426b839e45aa0f7c3a90be5069e9818404829f0e3c20940fba32209c2068c3b1264e4832047c08f14de0a9c51c408f85620aac517408d848a508a00dc1d5029e03ec046826b075a002c00e942701a2023c00d82c91122065c47f8797283d006e29c92cd11d6182c47d89070bc617d4474872f23a61c6c4378f8104fe46ac00d88a681a3509c33c80d1120e23bc0ca8199112223fc8e8859d247623ac0c088e901ee1c5c1d940d18bc617d4068889d0b3a069c39481ef127a242438b832083df178c2fa8729032a07bc19041a7913a002c00e81a7079616ec9d484dd0b9503460d281a1284e1a8436785eb0bc6068c0058013003a))) (q (q (ReplayFast.packedGroup 6 0x9473e802900063a1c02e8e3b00de3ff43bd8e911d4a021c2e9860503ae015c0714087804a39f41fc8e1d090e122471580e3126237b202ec0031d0e01447308207009e009473e802905fa390c2eb81d30c620fe413c8ea1252a038c243805c8007014473080251cfa00a4001882100f31edc940400380a239841038ecd05f6468413c812700a6395c8298ec90006038c94a91328007013c0128e7d0052067c3028f3507f2000c3d9928080af09e40288e61252a4efa001c5b31c7606840128e7d07c633ac1f98e1d1c56015c0218003012602e40068e0a80af13ec073857080a7015c028c0251cfa01441158d9d00a6016e219844500ba3a1a029c0531c5601441128e57045636741148e710346033c6f680790f663ffc02d818880f303140a981b280b7009473e8051044a395c1158d9d019e37b401482291ce207dc07092bb01c6094425286810361014e0128e7d00a208ac6ce82291ce2089472b81f701161f4419480c51c16014c74390d30311014e21994ce80a3031c72b808700b6014c6ce80251cfa01e47158031018a083c70590d31d0e10cc02884c30f6a03fc0718e711d4a1bcc94840c780a6367406780c51bda382c01f80690a71022e1098ee8810f014c0c4405b80a6367403c8e2b02b605347388ebb1c75014e0298ded00b60304705405b80a637b40128e7d07a2395c306863f00f238ac7ea8ea101aa3a44233862901c612442048859102642ac2628ea480a7009473e83d11cae183403192770c7e4e0c1e382f900f238ac01a808b00a63f54142840f22ea3ad40438e87085604b471d805b018d022e23392a680a7382c0318e910116014c2918e8680a738ec02980251cfa0f4472b860d0c7e4e0c17c80791c56103421680c785063e92045c035004a39f41e88e570c7e4e0c03180791c563aec738819d1d0e10b40128e7d041a048a03cc08b0a4a01e46ce812104b20a0a03cc095011618fc0128e7d018e367401480cb0856116c743828300a23aec0368e7102f2085c0b28e570bfa01e475287b30c223ffc08c86608197031c6ce808b0a4a109c0d18283018a382c0678124818f022c292846702420b54141408b8116458c72b80c70196367423384128197009473e80331d7638ec02680cb102a1edc2248155041e01e208cc0251cfa1bcc071820f0e01032e06586f71d51032e0128e7d25221dec75240c7818e0b6493b80630195031e04580c71b3a018c01b816d010d031e045863f19da031c705933f050a0c4c067817b1bd9031e0638e90811704640c3808b1b3a39c431f80251cfa01a47ea81791d42085c72b80db1d22434c3148e8701c610cc028862f0e0240cc20b4187811636740c38e8708b602520c3c08b1b3a01442158e71004a39f410b811900d23f540bc8ea11cae18bc20b80cf103237b47eb8fff0379046670581870117096403192770c7e4e0c1e383d11cae00dc73881a3004a39f419282bf0042022c21584671d22033470580971bda0834175408b806e3ad2012c1191b3a022c74c8025221e3982012c1d9004a022c74c81191b3a11940fc82d50506150c71d80271cae458c738820104d507e60458e99023236740f5c2310389022e0fc8e570232367404584631d2210ac0ec8e870c5600940f5884b1cba1efc2028e3b1c16009c73081a30caa14b46f641eb83f2395c08c8d9d0116118c74881d903d63a1a0fcc0250ebe3a9428b8f7524d5076608c8d9d259211640458e988233076408c8e9883c31d8c75241d9804a076428b804883b30254251829a838b009c72b41b39c76195470541af84424582092c6551bd9022e0128f8b0091015e0138e60808f3e24730402f811619a2012c0251d32011c0178e5700ae022e1f0804880af19a474c40498ebe3a92023c02f1cae012470580251d32367402b81251d0e114c7308d9d1d32062404580470c863a820c4c0951b3904966ce8095004a3a6421f80571cc2013c10d8e2b005e395c0248e0b008e3a840c480e30dbe049495241898c42009474c84a10dd219bc354875f1d521de47524047809e011c43980cf0bf637b407184a904d2420a092c851065240ea045c45505ed01c675482dd1d49015e0128e99005e395c023875f0eca3a9473882210c1100be0248e0b004a3a64715802f0422015c03880e3011621347ff918d107237b412880410952420a045cd9d004e398474c8211024a3a1c04580cf0db237b475080970cad04960138e611d32084432581250312192c144866f0d9901c66ce80271cc23a64108802f03521b7c39b87d11ffe0ca4426808b1d0e192c092848d00e2189c71d8ea11faa4a3c8a7412588560bda045c43f03c1015e0138e611d32084402b8fff109a06bc07186df024a022c743412580d204920d7c0271cc2084430092831d223d8c743864b0389015e108918d10721cdc6f6825101c612a48564049804a3a640248e570c02084402b80c51b3a11642318e871d2210148618f6283133a8431386d90919022e315843b0919015e0248e57004a3a64715802f030e009c73080c11bda015c7c48e8680af00ec0138e61042243fc07187370f9239742028e9104ee514c30e808a8093188402380251d3203146ce81890446018c024868f1d0e191402b8ea109823c9c21590af0182206c6f6885d25564bc40714189818a367431080251d32398485387dd103e) (ReplayFast.packedGroup 6 0x11c02d85bf0016069400e801b04a2070c02e829911de0f2c495873909a6016c00581a5002600643ce808b006214ac44e8cee811724f42f185f503421ca40458f570efa1ba47b2404780b6011c02e8934808f016402d9079008e04440e1404789ce145402383f709d2068c005801303421bdc049823902d20222049c1a3034208dc37b907881171c5c48440878b3a428a03cc73f000501c62dd93cd0dee1cc202ec2a70035016602c805b1159016602c82a71149016e07e805984a2006a02bc58f0a39015626f9448809f1cf4001404d8e76000a025d2d7009321bc7c09202808f1674005801903020d6c808403187520292017c3cb05e900ae0dc92f4805306fc2d04027847a00e411b4025863a0c6c1c8400380063a640128e7d088e00bc6ce8095004e398402a802f1b3a009473e802900560314705806900063a644268fd7256a12047ff81a319da00c415e87011bda395c04b803f017e0f2c22b80b3050a0eb41c880ef01d600ce886818e8063131c0138e61005e36740128e7d005200ac0628e0b00063a644268fd7256a52944258e5d034617fc67580e300661ba4750862700623a1c70e8e2b019e37b432a81f48067009c730802f1b3a009473e802900560314705806900063a644268fd7256a12040d185ff1c3a38ac06784f11bda025c01e8747017d00c62c89265251612fc25e84f7019e45da015c05500063a640128e7d1c1e3a840138e61005e367401580e30eca39c4018804b009a382c71d8315229d00c60018e990ebe3a943b28e71004e39840178d9d00aa009473e90b31c5600c472b861f035d00c6014825d09861584104402b80060094017802b08e611bc3748ff2804f009473e802f1b3a01540018e990bfe18b402788731d4200c4743802720ce3a743678ff301c5009e0178d9d004a39f40018e99004e395c0d0804f00aa212c42886cb0652429c8c480cf1c16196c6f64031805e36740018e99004a39f402a830c805f000c74c80311cc2009c0178e568063015401580031d32009473e8063006218943158e8708ba3a4402b803301c6121c2868e5704461a3c30f80488067000c74c802b006218ac743845d0c4e3a840018e990ebe01c2018c0031d3200c436786d90dbe1b8c75080e31d223aa4337875f1d4a185c3bc85f90d5100c60128e7d00aa000c74c80310bfe19440198e91216a37b44268fd70ebe3a940438e5722ca0572019c0251cfa000c74c85ff109a3f5c1fd85071096397402a802b08ba3a1c3af8e1d0f7e3a947158e3b02ce045c07487d31cad00c60018e99004a39f401880331c56395c11191911d4a011c33d405580063a6410d82110432367472b8e71008f0f8475280030ebe3a62015c0031d3219a402d8e87008e009473e80031d320164071802b03fe395a015c05b1d0e009473e80031d3200ac6ce808b1d4a01547eb94a50a0e0b9c92e807880b3022c752805d00063a640128e7d0056367401480551fae4ad424094a50a0e3aa437a8058811700ac6ce80251cfa332402a407985ee06c2023c0031d3218b4023405d8056062202dc0031d32009473e802b1b3a086c18640598ef242ea02ac84d004a39f40158d9d00063a6410d8e0f018a3a847059109061a3a1a015c0031d3200ac7308055044e19a202ac05700b2000c74c805504a6214c334405980063a6402c82111cad01660fb8055005639840018e99004a00e410c8e7107c2214c209828303e609942a18c0e80af000c74c80251cfa00d401b80391bda38ac72b850b09d50156015804680a70afc918402b80063a6410280271cae009473e80031d3217fc02980e30c3600ac743928d1d4219bc02a8e910dd2015c70580c11bda09a41fe405780063a640138e5700724e34116866880ab000c74c862d004a39f42ff8f630dc6212c85a82cb1bd900ae02a802b1c1501560128e7d00063a642ff904700aa3a4443981ac805701940138e570072000c74c80251cfa17fc8848ea110e6383c02c884d1c763f5c70e802b0111014e0138e570342000c74c862d004a39f42ff80530ca221344258fd70d960af46f680571d0e4d641168e71214e43047058e3b0caa20247154057804a39f40018e990c5a17fc0298651109a3f5c15e8ded0596212a029c0030dbe3a62028c5ed0d59000e0288e61038a000c715916300b9000e02d86391d42000c6ce805322e63a1c01c805700f23a44233938d0cce382c37987c724f2038a03cc05b0c723a840018d9d22e63a1c02b80511cc2009473e84b71d9220647eb9137090e1224071940b1bd9016e0018d9d00a645cc743803900ae014473080251cfa016c8b183e11c563a94895880b1cba414c8be828280b739c40018d9d00b6119c748805322e63a1c30a805700a239843308ea90dd63a8425b82012001017673880532322078202dc05321d5015e0018d9d004a39f4215842f084a3a1a029c0031b3a01440f58e608007009473e844900a2398410180031ce2009473e80511cc2016c715805d1cae08bc029804f0252181402b405d809e18340fe812880b7000c73880511cc2458c0e24057a27a038a029c0511cc2080c75080031ce20144730804f00a6395c8b18e2b20761ec436584dc8007014473080251cfa00a402b90c90005015e012805b1cf9000e0288e61004a39f4014800300f22052001c0531cae01447308207009e)) (q (ReplayFast.packedGroup 6 0x22c9b2873883db194c0f6864c8403463c3d39010830f015c2dd8123030e0f2c348818f17ce07545678201024616ec3fe81f517bd08060918bf702461a442dd83cb031e07541558ace830f015c0918b230246061c14c8ace83730ea41674187824605467ba8bdf04222f9a02bc15100ae287c0c38bf518a608040dc82d7854e2bda0dcc195187a02045c7834303f6311c1e58397075a09140468f7d185a1654266847728020ee4116870d102219e435a88011f621ce441288710146029c00884ff09264e841f7870f0361061e189805782a20b5c2c7818713da06641cb82b114420a7c4dc8a0f0b5e134c02b883d108e3e043d781b904af0a9c4d141b98796066417c89cb0772406c1e9878b055a1ad4196832f0e66262c91e89dc830f0b5c0dc8257030e134c26d82fd183e02341538aec85fb134c17e4187854e0e5c0cb858f05fe0f2c156818715da28d42d78057107a211c7c087af08322b041dc943307a61e2c35a832d0e6648f20c3c1970b1e0be40c388470f5e0ee42c7841910222d7c52c941b28650bfe0cb829f1682097c02b425783720a9c16b81b9032e163c17f82b1187e2be402b883f108e21c43d78257083219e42a983b910222e442358f9c85ff0ac414f8b5083730b5c0a8819717ce134c18181b9159e015c41e8f8105fe2fdc12285af1f0e0dcc7ef84d90cf24c245ef42ff832e06e45678057107e21c42c782ff05f309141d683cb25ee4c5c3a6808b05221ce405e80bb05f24d920dcc58f032e015c41f887105fe163c2d78197073a015c41f88710ee61c3c41e8f810ffa2f7c26981b9054629aa186c0a527a106e62c781b906aa46bc5d041b9a5aa120c05293d1037217a45d0832126a10c0e5f3819706022c8a17fc7e916d50b5e0a88bf905fe2fe451182d716a60c341e583b9032a0a9c57d8245011a30c42c6815d2866211c35a87af1f920a44408806901762e4c3a6852b05f315e408b42d7832a0c0a0a8c2d7063a287c62983c51836054417c834125c10be616b83b282a350041e28c1b143e2bdc1ce83b3171e054417c8bc682a31c5c1de81508767287c98192e086b32bdc1e28c1b07660be61ac82f8876708cc5e3431d85ae0c4e5a783131eea0c6e6168c3d042308446ef431385322bda16bc31d062615942c783c50746306c18d89cb033a1c5c3f489dd10ea0d643f6898b2636168c1a08181134603dc16b438d817a02521adc4d309b6307a1a0c3a30b4641ac7be8181029a029490c850e86533f4441b906b0152038410243218d6a144a18ec3130aca26e42c7831b13961fa44378f812392283a18dd303142d0bae26982ea86334c0c98d431787361362189c56514450c362698c4086073104180c4d3035d0bfe1588c5485fb0a7c5a042fb854e4c1217cc2a315290bbe1e1864885d7137c61f42e785ce2aac1518a4685cf0a6414e8a3485bb16ec0eb42d9a36204749e3888285ab0f2c348818f05a704ac05242cf8b3a205c0c0803d05950b361d488170b3a4be408982cb26760b2487742cb8792068404b908a82a346bc39e8150857b48dc0058bd68567024c0d9429ba0d60812141c6bb0992473a13bd1c11f7a47e2134c0ef04d109ae91b810117ae494410280a9019509a6036814884cb132435d943284bf12640c4425d89a2512212dc7ff10de0f4c3b1834084b30e5c8d78f77288d094e3cb84028477041c7f142338e96013a118c7550ee508361e285bd041a447a0bdc17b022a084c005809500d606fa117c5bd00ba064a116c2ef102108ae1c99446845302a40568018844f1844307860a8433086491b42258e2e068a111cf6d06fa495210ec32f0345086e04b81711f2a00d400c42198b7a13f40838115042649bc02e8019042f10740df42138b7a13f42d1818d0322193c02e83891c9d08463d688852391083e2de911f078a2f5c91b820d8016063a104c503027e04148894207819607e2102c3cb014a062a101c047223508063cf819a83ff0e8c1e28124808b0ec42d48623052e011428b840b0c32182a0fec0e1258907e61e28013224107d62cc84e70b9107be2dd81db8b32076c2e441eb8b32139c83141e18f4e463c93941d98c8e0bda096c3ad1fd6029c0c080ab0259075e2cd87910b9501e617c807883ab16741d68feb0016060203cc74b00f1074e3cb93ec838b13a485141c38b323fb20dfc5bd23b906f6052819283730ae41aa91e106f200620d9c24506fe0afc1378fb1007e00620d8c5a3008e14820d7c1790ad61c4a0d6c3b10b5215ba0d2c339067e0ccc4e141a3872e4c349d041a18b76067e070818e833b163c8e391f883130ee41cb858f07a61d743b191bd2879061e2d885c282f30efc26986bb203505762c6833482b70ec4a02415381022de20a6c0190236029c626414580be00c49e0400b80161952096c00b0e8d04a60058662824f002c1f3412580161cd2091c00b0d890036005800c8243002c18b4119801617da08bc00b03dd044600585d481ff002c38440fd8016147a073c00b0a35038600585088197002c25d40c7801612ba060c00b095902e60058320814b002c22b409580161042049c00b0719022e005831880bb002c0a2405b80160bfa02cc00b059d011e00582cc8063002c1ec40218016211200ec00b0475006e005821c8033002c01040138ae6063a005c00b0546006a005c05903aa) (q (ReplayFast.packedGroup 6 0x8ce0c381d580ae1d9c2d480df078a3f3c1d2815b267a087c04c82c907220c441eb418780ae1d9c2d480df078a44840918f7509e2061c0f182451d7e07541718340830f061c5a88c3f042230ba0eacf750b520f14890812303aa061c1228ebf055e11a417a835f01d650920eac74f18a1037e02b80df046606ec0ea423380ae037c8ea81bb064108563c8821483a70f2425c41bb879612e20a8c2690515037e02b80df17ea054412981bb1eea09ac22541bb86362d3c0f182d682a3037c5fa823300ae06ec14f8b4f02a20b5a0ddc0df17ea08cc02b8c2d187a08445a78081171e0b5c1e585a907620e4c34f8665048a1e140d482f50e1e0d149fe82b51c09037e119805701be074c0cc81bb1eea09ac9828ace8377015c1d8923702020a4c5eb85a90ece2f7c5f382111646078c1e580c7267a02641c89195035b491c30586e70359037e02b825f01be06ec133826b054e386a133c1d503773dd406f41518fde199430f83af0d3a3ec401f824505fa0f2c71982f525be1c1c04583c10035037e06f815100ae075406382fa82a3097c06f805703c60ebc14f83e71672057441e88471f021ebca1e93fd063a2c241ab826681bf037c12f8313077220f44238f810f5e50f439981d5054e0ab44d18373146a20441e382ed1571037e12f83b90b6208cc02b835b062620f47c0878d0d6a50f442087bb107e209434f860b075e094436787670eda054433282451f620f2c17c803f1c66187c39c80a305224b7c1c8828d1f664d4416180b50a720b34396801b01be1bec2c685070cd619dc27684750856125c2498f350c0a06ec4074151862620f47c0943d108e1ebc9fe829f07ce054418e431382ba0b9e2b28a0482a30544584425f85ce015c189826b04bd0c4e5ef80570626057441e8f810b520ec499d925923f22e82189c1e307e50b9e2b289ec84bf097c59142d381560062119c2330642078c16942d989aa30f2068c7a101a108ee27f823a85a708cc1698bf505623142169c05724fe094c17584f10f423a4a129c1d3143e06545fa41d38332065c4f6415186aa06d415c90730bc20de49a08247020a006202bc05702a2074c1298afb05322d4c1e182a324522a62129c15100ae074c0f18b53053a156454c41d382a22fe414f8b53054e2bec0f1805682a3015c0a881d305a60b64129805702a2074c16982d9078648a422a42d985ce10fc1b2901485a7474491d81d505a60a9c55c8ac106e616ec1e5818f05b22bb2169c2d303a90bee3a5800306e60a9c39e8ba084f70f1c9094233884e10920eac2fb0819074e0a88057046607541e181d31d7e487c12283a122964b3486d91b503f6104c395810102da103c13d80d718ee106213dcce9083107560a88057046609ec1fd83650742452c91d92cd0062104c395807b0626032406b8d8503aa05d2189c74b00060c7415083058e7a2f22119c233025a0542119c15100ae47441f3923b1fd200c4209872b026201ec3a590ef00d208cc06b8d911bb636a418e8305053e2e82119c31304650f9e1f38a6b053e291a1f3c2ad053a2c8a0a8c05702a20fe422183c307ce2bdc151922915290f9e02b815107f2110c1e192271f5a4b341f1840907cd115622a8a3505562a5a22ac2af05462be2225caf705322d3a221c2e707463ee221fc43f16a20aac555443f85420a6457c43fb87f6291c1578b5087f70a8414e8a9687f30fe461e805707f6078c5a743fb9eea084461643f980ae078c02b81511eea489c96683f907ce0fec58b819d161110be06e8f54881b2aac14f8ace84bf0c045f3415180ae054412f82a705462fd45f38a6b0ffa2f7c8b4853d16d606745d0425f80ae05440f1840d15ee2bb42c7819904be14720f1c3cb048a0eb42088033040a029406581e3032100ce0958101006510365fa840d159d054602b82fb02a20a7c5a78aab1fd2156c5a3415185f62c8c0a88ace884f0a9c1558bf6884b2b3c1588af8864310941908b22884b0a7c1508bf688333f1434542d38b760f2c0c8818f05a62f9c096817f159e1ff45ef441786fa4dfa119d1d104662e82204c405073a1ff420444138e2e1c545c44411875a25da12bc3a304ad10367f4935284af3e3c12b92588813309413b8bb6880b156c57843fd84523f421fdc2110ab630921fcc1fb040f488c08580a7040d0fce0a88b2287cf2e0c0ce8bbc8397091437786f5269609bc2ed81ca87c7169c7e8817f224202a408080cb04090f662c785c31fa6408a1b9c73d15810c7639e8cd2859b1cf45db42578ae64cea0c3cc210d92061a0fdc1090156445a0c3c5311d19015e0c381fb17f2015c153829f15f604b45a941fb8246015a0c3c1fb00ae061c12b82cd1eea2812166c2cd0ffa283a166c9a3059a04b44dc42cd8422283a0fdc057059a0dcc18e8187054e0ee42dd8195017220cc3488ab9016a02ec576834303f6204457888032142080c3dd8add014601dc26780de859b0dcc18e818700ae0f641e58195072e0b341678381054e0ab455c8aed146a0d0c2db81dd27c61c321f0c4e90e610f661e585bb1066063c0a482c901d240421e8c5b70e190ece3b4900e86e7015c18e812d8b3a04b2190c2b116a10c7602b8187063a0a9c14f8aaa863b0654189c29f075a0b3c3a5804f162d0c0e1d682ce85ff19fc9c542fd87961a841d3824525ee37f498b846b015e) (ReplayFast.packedGroup 6 0xa7c1538aae8087033c6cc403f839a010c01f829684bf00d412f4385846e08f401c808883cf09140f3437b9d5a4bac137435f844e197a1adc083064f10042364259829a096483841418282150a159d1f913b1079e0f382b3072109660a692ef24be0962093c50f03ce049a175c1e9064d096612c814d05d60be412b8ebf036e0db2175c2570b7e49443cc42b3858207a4159425985d605341d0835f281a208c2de83c526fe0d6c12c83d705c30b841364373883618ec2a1435fa23e053207dc6a701f61fba1adc3c525de497c1b683d6818b38540628db085d705341d082eb27390d66835820a864f1d1419341418a021d22029c14100a50bae0a6835f06ca0f542de82ea8013005c004940d045d09ce9a4827286ab09141d091e91f95057e7128d8902be3662138d1a904e10cfe2c7858d1415091e139861b04d9028612380a085a7114c2238dba84a70ac414f82ad149504462d28110835f094c0d782d2862316c480c402f848a00ba057c0af27e2167a13ac3b725a104e61398271008609d2097c139025e0c4219ac6930bba182a190c29f056226f20d2c335034a0c8219ac1a5069e0d144e0432193a60d245ac431ba1322dc438a8b6886270cfc52e431184162f5a183c3ad07224b3c12286cc85db176c31d840b08dd0b4e8fc8b0e851b492c288837b1e2d09a61dc83bf270d09960538264837b0f2c0de4265815601720dbc245036d097e01b8296836f0eb40db4253a3f22e72119c13905d9082e05382d282e304e429f806502e105e62b2855b14190536105817924be16f47ba83ad09fa168c981906b1efa0a34092926f03020534006838900d6161c2a3847f0bda17943a4417984be082c129817904664f242b28f7524be095c132855b02ba280a132c83d1f0247e414f89ac8467497c2de82530b7e0dac13282330f3a4c544e8426586d616fc3b6879d262a156c4e4417984be497c10582530b7e0994134925104ae05e2182d2470c161a7c3d04269858e0dac3ce8e7306860cbc4f14265858e1db43ce830484bf097c1d685a305863dca12fc20b25c908ce91b8bd724a2509407580a704ae08ca0bcc2c70b7a3dd41298179246e2f5ca1280eb014e08ce09f823282f34bf40bc825f166e0c0460e425f87720cd4423829f0f5e20444db417984be157450081791365097e1dc8335107e211c14f88710f5e474c40889be84b30e1c9d1827484af16f41e58191031e04fc0524233817e063210dc4d309b62f6a105c1e324aa16f41d68f6d1eea094c12c82570436097c10592fd04c9082e1c383ad1eda16fc1058233249909965c38b0d04ca2e0212bd25f075a3db47ba8253058e095c9fe87ff100a3e0441491f90ab605745da4257a4aa0e1c92f85bd075a3db42df82690416095a12cc5b103c6497c1d68f6d1eea16fc3b6879d060e086c395825f1d4e096438a8b5c8437495c09a821a860f1db416383058e2e50a217dc32f0e36068a0b3c10102cd0bb6097801884a716f41d68253079609140c8818f01761b5402e42eb831e04fc176911e84a7094c2de83c5031e04fc88f92ef05da0bac3de42ed878a4e8c1d680bf26fe001c0a6911685d716f41e2818f027e4e8c9e4827526fe3f3c88b857905c50b661088a1285af282c1088a14859b0adc19791e6858705ec0c040a1814e02842bb8f7285230cc428c42538332094c0cb8f7513ce099c4d7428d9efa084a135c9e704cf08444f4425f96ca2c041088b6684a7495c92a8387070a04d4111925f0b7a066412f821b04ce497c92a8387044616f41294267a4ae04d492f821b06d1097e0cc85bf04be0d8c13382698f3a08cc3d0426786c6082c0cc825784ce095c0ce855b17e5097e01182538b7e094c119879d0e56097c133c55b173d097e12f82578ab62da2129c7a104161cac129825704bf42642e84257961e0a845d2425396de0a84580421b8412042c10d922284673dd41d6869f0b522f5c305886504de029c30f847f2395082e2d48bd7241a491c1e786a52395008e1d6802283ab1cf483791f8839f220c0e78306830f4cf404c839100a30b7c8cf860b0bbe01420b3c40f1f8a467a0a7d1ff06d903ae00880050235018602b85a901be0e9409183c522423f3c928818704be01847b6803301d609ac0f180c7245e08148cb84f1008a1d2c0b4816724b6199c7a440eb81d6061c21f40eb81be061c030855907f5018606f812300ae1d9c2d483c5224249440c3814f1f9e075405480eb074a082c981906b07ba011c0e68233014a0814929806100da0a3c7e2919f085218e41eb823906d908ce225819713460a644dc420b81be048c0efd31b25c2287a0eac1d501d7061c0a780df0246015c3b385a9078a4484928825f1f9e0e947ba80a709e203ac00880c901ae0f5c0ef811b068214c43648e1900be372a0efcf7f05c609141fd40eb803203a407593af048a0bd20c3c0570b52037c7e79121078a0e943b391530f261a24388815b232e0f6c04c821f07220c44804414f81be061c0a781df07c610fa0efc0df00ae053c09185a92242097c0c38fcf02b6465c2788257043e1d2c804820a829f061c02b85a901be0f1489092511f9e0e9411980a904a64c0c83583dd008e073421f8455014a08149a881df00c23f14a25814f0515097e17582d918a1094e06f8187024611541ac87810e96101400182ab0609))))) (q (q (q (ReplayFast.packedGroup 6 0xea47b683e304b24d4a1f1d16907523db491183c124ae4d4a135c0fb04d50ede2a880de84d70c641f1826b1eea0eda1f1c319079e4c0c2ad8be486330e7c18c8009841a00221e7c197060108362d39121041a060a18ec3e513c10aa63a5831d0005079e2a889b881f70a7c07d82a707aa2a7a07dc29f079e0a4c1f183f9079a16fc182872503ce03ec15441e7833215944d9942103cd0f8e14982a70aca264a1e7c29f079e0f562a883f8879f06641538ab10b1e062455840fb8d3e02c4814939301f50aa62d286a705510f064119082874b1e7478a43a18b1e06221c4c7431d850dfe35093aa86830dfc07a42d386820b4c2074341888211342278dbc85c3372421d8dc083bf052c0ef427f8d4a1c8430540e781ce48da121c399048609fa16ec5bd079d0b663a593bd0005077e2ab81de85530eac6c64201868a080201fc3b10b52483c01f427f8d7609fa087c3570572439a081c103021e0062100c34d14b507360e68123039a0aa410089e705b2266416e83a485b327a4108812d135d0b0e33e91ea84030aa40e68201053e0a9c4d9812d1339080616c82012606165c1dc82e110de3e048f580df064248e47f583ad05850c8627e85970b7620cc34880bb04ae011c810820285c316543f482e1138e04b410889aa85b30b7414f832084030d0416c80df24be41e42748201025a0e842af8388874327dc10889b0840313a4100876d0b3a16ec91c88330d2202ec08b872b034a0dac1ea86f507420a9c4d043a18eda1c5477b8f0d07e227d21c4c9b70422283216cc04b05b204b414f89b686830b7450a8211064326fc096840c85c3165481187e913290b661dc91eb110221c496b902313410aa6154841314110aa60e682a906420b62154c1cd05520b8450489a70ffa284a170c2a90562266417089e685530aa44d38a2903760a644de42a988260aa415889f285530aa44cc81bb053226ba154c1bb055210fc4c942e18eda0e22110c2ab1331073650381cd06820f141108a270b2a0f8c1d083d7083e26ec1228a1108ee13340d989df2362220441288710fd22734170872707810f8e1108a27140e109c4d24341839a281c1108a270682109c4d289ef13be1e744bd873d053e0ab44dd898d05f206dc1b582571e290d062138341134908860e68a0704421a7c91b860b06820b7c0178428868306cc21442f58b7a0f8a110c9a50ece0ec40ad8bd724a250e40598099053226ec1e58257040a0e442f59074839b10642798a07144a284417a8a27054226ec23b83a1055e26343d591fd139a08849fc80a310ee209c0e642f589e610645038a11042226ec1e1824505ea3afc12283c30ece0e8491b82db1ff20d04a1244438702092c99e44018802108221fc211133d10a620f89ba884f1ff45084425892a480220fc2111421106683f8a24864304b419044138562279a207cf1d08923722200c6350801102e1588986881317643a044018c863e24147432185420c844d743a58712279a18fc2a1135d0c467be804705ff47b400c42d9825a0b644de41b387920eb412281b2849b092c20440fd83ba0ec48d2828f0816093407e425b874e09142e093a883cf136c39d8310836706cc1d9869b0126022c9d841b3848a0f241d68fb108d6029c0f38391051602f40d94231a4a2421c91b404d8e9601320d7c1af001215944f38259054e26720c4c3970772062412d88011f0221c4118943c85c71714a234009835e00241718a0904b20aac4ce42e3832e15940d78009141216c412c899d00aa083c5054009801206bc26982e284ef0c7c41f400984ee100c00442778f260bfc92f85bd04b206bc0ff8197141626744eb8a03073a09da17fc1af0b620bfc92f85c3107a3e042b291af13ad06be26d81ae87130e944f44271833226620d7c5bd001206bc92f82590aca06641e5819104e2056c2008389074b1ff44f9438983fe1ff4207427184e226620d7c1af054e06bc92f82590aca16341d28996835f497c2b2858d035e274c1de83891d8506be2b2825924be104c10784010b5e06bc1ec883d23f6278a209c58d132e0ef40ae427183fe0532123c5bf27fd088675f83a1048a0b841238fcb04e20db435482210cde1f32207c55b1439103615389a888171b049994409878e4142202c02d03cd10064cf8a150cfa0aca17fc5bd041e07fc97e42e38aca28020a6c5650ab62682004c5bd029a447441183c500120e8c12c812526fe4cbc99d9117013a15e408d82e318350b162b285630ab627e2141c3bf050507561de81d483db107c0f641cd8b2a0bfa0a2c145215906be2c682c4830b16040c2415f839a06ba0acc15902bd0d661d6835880470d8c011425d8b5e09720d0c3c9034101e6292807887f70ffc27143f984b201821f9c05f27010f9e12291a485c33afc12283c307420b820c2c57703090f06235931c875f0f2c39c421b875e1a7c3c2414d8782096410d814d054e2b920a6c4d302990f0626d814c8437086c0a640fd81fa0074373860a82bb1cf4761414d829a0f0492f815c87c701740c743c183320f021eac72b1e261c5c38a89c8879f01740c643c184b2065c4d783b7853226621c4c73d13a506be0d78b2705562a8a0d7c2a105322b4a0aec3b7035e0e2444382991052057458f43b787720a9c14f8aa715421cf42c68ec2874b1cf4188438995960c0455141cd8562) (ReplayFast.packedGroup 6 0x6244e14015809e07a4117801509a6271a00ac1e9009e08bc00a89c1077a00744e8858f02b900560f4822f009e03ec00a89c50ab601744e44015802a03ec00e81e9045e013c4e885b109b60f644ca808d03662702027c0d10742034402781e9003a278c1c982e2811b0ef400a801d03d203ec1fc808d0e860c74761404f809e03441d0801d03d21032068c01d0aa2015c00481e901a2134c4f440d181a2163c2d8822a81a300740f489f300ab15440d7404f81f606cc00ac1e9009e00540688055026e0fe412e40558562278200ac01d029a00540f480550ea200740f48a290b1e05342d883e3009e170c07a81ae80ab053402785b103d2137c083858f00aa265c28986b7133d041e0f4801d009e137c08385b1029a0f8c4d489e307320adc0bc81af8012015a0bcc04f03d200744f183bd0b6205341f183a301f60f0c11780f50e8646cc2a4854f0b86220450e89ff0ada1ee40ff823b000609042bf870a820f16c408382e6829b013c00e81e9045e0fe40bc84df029a27444e0858f077a0e220bcc3f9009e00740f48a2913c2163c1de87431d863dd484b414d87f200740f484df1eea041e2d8831d0b8620f47c091b313c60c5c4eb404f83d2013c1ea825c81a308bc15889ce809f00741ea801503d21d440f485b1003a0f541f181af01f6013c514800900ba112c030405d87460ca2027c1e90b6200741ea83e30b7e1e6421f83a327c20a9200ec5b103d208bc07d804f035e1ac400e80d10ffe3e0490087330e76018408386b91ea6135c05293d100b9041e11780d1100a20a408385b10b8605342c5839505c6276a00ec1e9045e013c07d81af0d620074068410789a605e2068c2a727fa265200ec3b1035e03443f8810701f60f7438e808b0d1a007434e804f0b6207a43ff8f8124021ccc0f6858513f507b687181ed047608a2083c1af01f61ac402781e9054e0532068c1e90ea2013c1e680d1035d013e02781af22a607a42a8806125ca158c02d89e4809f07a40d7810713e2091c0f4804e848f07a41d880fb1fa24944054855b01c20a6c50d4107820e137c07d81af0d6207a41178247009f00240274247807e16c42df89c313a626643d081a506d60e649068d291d6e3c243fd84a504aa37e2083c0fb035e16a40f48247224200247e892510152038410281072635091e0d784df01a106be0d7841883d3031c07d4093848a0f1c1d9808b048a0f1c1d98fc903d21014049826e83cf091c0bf40fb8aca09d407d843b1372002413a80fb087626bc1fc923881f7149407d82a904ea079a154c275244e0aa207dc52504ea03ec179844907150bce29282750a920bca13ac56504ea0ace004841884eb0c041df85b101f60edc1ab89e904ea1ffc7c0878b0e66156c50682b307422852159c35701f61d9c15984f500c216f480293db028e11f405f845580d6150a1dbc1af076d0026977800881a316fc068444b8b5a15244d08055143511267f4817e888f065c4f944418702432a12ec2b1054e269a0d7c1af04b205fa00ac17f002a27444ca89cf04ba271a21fc58f04550a964d482a5132110ee1fc817e884f08a40c14423884611e4035818a873f032c0c6439d8ae6060a173c1af0aca2884173831714450e2e4dc84f5135d0a0e5908be505062f721aecc2b05062d321abcf7502fd0d062c991f2809b042c026433fa60610ea173c1af05cd00261d18008858b0b14608420d8746083218ec33f03990c6607d8b0a85db191c176430da4ba182a13bc39d204647045be424b89ea037a115c2770b8505fe0bf92cd02fe154411180de83ab0ccc15b81d4835b2aa41538b2082ff031c2ad817f25de10620bfc17f03320a9c115417f96420a6456640c78dae1062028c12b07961d9c91b85a9018e0ec4080933d04960e448ca81ad00a104ae0bf831902560c340654319879608140c78101006615ec1a042f38aa22d1a115caa906022baa09bd1b31eee08aa081d25f01bd019e1b0905a802b019c081801505e606bc06f85652606066409b42f3a6060b1c07d820901be06640cb81378a9227aa099c5650aa227b2081c293058e03ec1e5925504d503d641e883f1f0221c421391b3063a278a033c319073e0b1c1b0905b01f50056163801501f501361d48363009a00b48a3404d86c60ea415c835d049a04dc8f080188073019c9af4015879608bc02682b9026600541ab81371e8e07a492a8f8f24b215ec05d810302de03d4102803921c20bca026c38b079608bc92a804d01bd0e2e1e58fad045d013e1c5874b009e277221dc5a70d66045a204c4090bb217c4301415182a20e42214c3cb1eb2062a213d1b3132d0e2e292804c845f4c0c1178525263505461c58150845f08bc03043859f120e12117c427045d05060a0853e884f0e7c004422f858e03ec06f81af04130f2c10492d5014a4f4411743e393e2266402a89f284d7154402b40fb81f609ac21383e316024bbc58492cd0a922c1a04ed40d0139109e13584270aca26aa213c5652606156c4db43cf8bce4252135c3d504d502860fd80a10196087a135c427079e09ac3de8365053a10a20b6c16b02da07e2214c2991459109e13580fb083f0a6455943cf81f609ac1e783a3001210662a880608827155c03043cf879e270a0fec1fd081f4edc10f43cf879e2d9a1f2c68517a1027604e801884d709ac07d83e39b3e)) (q (ReplayFast.packedGroup 6 0x1d2c034c79d17f50136026810e80930a4c00ec0490246007c09580690092167400f8525011a041c0a280a1213a16d400e83cb0d2203ec39d81092402404444090ad008221c48e082f10846057403881f308121c3c55a877716e5057613b8ab6828b041c03480a116e22d945b387fd1565041e024812d003d03ee2dd82d480d301a4091804880d303ec292801f00920234034874b020e1db438b84f50e76480c440855510e21fa42ca81451fd20a9c2dd812b07c22b5a0a2c72b01a6037406b80c91bfe3d546ed8e2309d2139c0a24107803e01242da854b0e76480444187f3054e05749058fe91eda041c563415d8376078c57a410786fa20d42dd936c81f7007c024808d00d21cec292874b01f6152c083812b1eda0df49218fe9003e1494a1c85bb0d22063c9e6807120f202941f090ad08f21bd4020840901c60f945644107973e078c09583bd02b903ee00f804900d202845d382b7066616ec1e58323031d028600f81bb00910236024808d0f360fda046c1bb003d01a68e880498092007c00481e30256014455d8b7f170a1ff45cb40498012007c292804907464b3491780690142478c54d872b0e9603d4083808d02ce3d3c07d81ab1dad059e0048049003e02848f192cd07861cac54d852500d20e8c3a580f508060b6491781fb039610ba083c009020d0236004839b14c6023454740fb80120e6c5618af3011b1c6c2c9808c81430284034801f00920f0c09580090336466c3cc80fb246d0286034801f00920e8c91783c3048a07ec8ef835523360e44122879902ce48da034d2270093007c09580690e2e0284034810d054e00241cd8ae70b2a01243b9410d83c6007a050c00900d2007c0f18ad1014204ac5f040a180124d52027c7a3009d01a6004801f03c601449cc8bfc803f01a4091801f00d248ec0868b0101422c3491d804b160e3fa40e340a1821a01a491d80a0821b01a4091829f003e01a491d841f1fd2152c5b4408da7861dca034c009003e023418c930300d1023600f810d02d20f147d68009259a05b429282d90e9603d43b68a9b0e5602320b4c29f00dd043600f816d0a4a0efc07a810d078a3eb400485b502d22e12086c01f021905b60048f8f0ae616ac7cb8b850e760efc0b4c6bb0f1e22143d682991bbe0a0455d410d853e043209bc009053e2db2086c00917fa0a4c5b640a98012020200fc54b026e02a42ce812323a2007c0b4814d021a06b20b4c3ad1eea3fa40c08b3716422c5407b85950e2e0b3209bc29f0a4a007c05491d1024604dc3b682c70e961cec2a5814d021a1cac18d8b9f159a2f946b8824282bb2b341618bdc829b16742dd9011082e060209bc01f0152048c8e885bb0eda0b1c0188fe90822003c098839f00d60a7c292874b0e560c6c39d8e470a523d0a054c009015204dc5929347001202a47f48068826f002405492cd00d1045600481148267002414c8ac281530a7c004801f0eda0b1c292806f259a1cac54d92270e960b6407a808d8f7a05b4341406f801201ba00fc08d0246007c0548b290a960a9c5a68fe9156102a60468123003e0b1c050d20b02660284158854b16950236004801f16ae482c034c54b1691007e14f801e80672f5c91b8101045249442dd80a9073e017c0348f75007e070c905812323a20da411c907906be1294186401f8066048c8e882c70e7609a404681330b6a2fac35d878f110a1eb414c801f15aa3dd45f141338b3a16ec9058bd724a21e448ea85cf248e407c906408d80664744091873b0a4a1d2c163808d0f364f34395831b1ed1023690581230542023208acbbf04222ee2037c7f500123dd40374033853e00ca06cc00909e500ce019800901b22ff496681078a96313a06cc00901b2041c8a987f4820f48dc90583b10b524cec08383c50f26087c0b483da820f00242a58bee81b300242d48f750d1201be5f0821117d100ce00482c70a4a066c926919b03921e841d8923700664d5c36480d9244e1d2c07a80fb07fa04c40378e450a523cfa07dcbd7076216a40c340d98012066c0e486c926ae49445eb92370f423dd405384f103fa489c16c874b01ea375c06c8f5081eb00249de40d180120702063c0c3000502862a58b20811b152c5f8405580123e9a027c009033500565f48009802a06640048055009d0176036850e809f00540cb804f001208bc4e1855100c2497c0ce89d280ab1db402a404f80121db40bf825904d500260278015032e03d404684470746002403080fb137e416c2a48a1d0b464c0c83581ff224227442bf8115040a029408e81d513c606cc02e8443061d023607a817f1fd23dd412c8061011a028405a80c701a103d67ee801501ea065c08389af24a2095c20c402f8b52086c0d982df005d041e07a8015032e04cc08389e68267005407a81971eea0a641384107802a03d40cb826681eb05fc12c8fe906164d4a027c04f002a065c07a8447074603ec4df85bf05dd03ee00a819701f63dd414c89a881f700540cb82d681eb05fc7f48f7504b2018404681e7014202d4068c54906ba30ea046c17f04b23fa4996404f8566013a037c06b00de087a027c015032e494402789f1011a018412b831e811b013c2928132809f00540bf8fe91eea096403080c7019215241414029848a0e9c12d802904d900761538abc802b159400e81e9045e013c4e8858f002a) (q (ReplayFast.packedGroup 6 0x3f3ca0680648027018400e83c50746050c009911d0ae615fc7e79121007a038404c8391224a0f5a009c061003a04f40a183fd039a048c09081de801b05f40c19009002500261e29075016a048c83a85f30f7a002437b80e9258a003483d85731f9e00e483a85f3001a15cc804806d258a048c1d18061267a01ec00685731f9e15fc196811d078a0e8c9ba82b50722098c11c836d2606032a01ccf7509461394204812f05320512004c7990d92002491b82bd24a22f5c27880e901f6494c9928f75094641ec036874b01c6182c70f8f2b1e7e3bac93586dd1da900c6962812301ea15cc7e7800b0e96031c1e283a307ae01b428783c502460db401c828b0dde19d401886c3007e512a065c11901c24b14006812301ea15cc7e7800b0e96031c074801900da032c84381270a1e04ec2529196824f032c843811902460384962800d01ea15cc7e7800b0e96031c2bf83c507460f5c16d82e9024e045416284e5006104ee1e283a307ae048c73180390dde00c2006c3c5223a00340c741278232077c0e640ef814e0f1405ac7e3224101f61e283a300fa44740c780ef001a0e442bc912080fb0f141d185730afe3fe489040658162029c1e280ab05ea018400e83a304164e8c2b9857f224213c4032807d016a091405e812702a2081205ac3c505ea1b2400481fd01ae372a03ec0b100ca13c405a832d1d7e01f205ac0b1078a082c03284f1014e02ac17a813b1cce02d410f8d7f24a6105209dc0b100ca13c470380bd00fb1b240048e8c80cb30840ce84cd02d9014e029806505be0bbc19c8023003a018409986d7057501960298163065a019417181cd068a090415c8379067d0196080832d003a042c0b9806080a7058c196826703a601f40e0833d05360ae400e810b0752439c9118fe91f2e0a4c03080530e0615d42b9813b0416151c032816e83a7058c13381d3004601520e9c16304ce1b5c024826a82c70d3c1a4823302c602a2094c74b0f3a03d472441158c160ec43398bd680f30f3408a80790ac22e3203cc2f3173204a44e780791722159c10c8b7a80f304a44e78195045e0bcc5cc807903a62d8a179c305139e08bc0918b6f069e0e5c1798b910772480c444819526150bce117830d05e6497c283830d060a1db411781230e5606941b587151e250c363b6822f02461e6a185c3ad025a3fac0c08265014e03ac05f90ee860b08bc180c123021d0bce8d68b8c801300249ab41cd8012073216cc00905b1054e004815285e3002454d42ef801225ea176c00906950b9e004833a85c700243bf42df80124dda16bc00913490b560048aac859b00244dd42c380122d5a160c00918690aee0048b18856700245b042a980122ee2152c009175d0a6e0048ba2851f00245e642838012309a140c009143109de0048bc284eb00245f7427180122d22137c009189d09b60048c1684d700245fa42698012314a133c00913dd096e0048bfc84b300245f0425580122f52123c0091575090e0048b7e848300244e6423b80122e2a119c00916d908be0048b94845700245cb42258012287a111c00913bd086e0048a248403002451341f3801227f20f6c009158507a60048afe83cf002457741e180122b9a0ebc00915a107560048afc8397002457941c98012296a0e3c009149107160048a368387002453141c1801229b20d7c009153906b60048a8e8357002454141a1801231120cec0091885066e0048c36833300245df419780122a220c4c0091675061e0048b4e82ff00245aa417980122d0a0bac009164905b60048c3282d300245c24167801230220aec00916f105160048b30825f002456f41298446007403041158066273a045c05f268500ae0158fb301160eb408a409381760682045c02b1f660f1c96f809301160424160830681271a6ca0a402b87ce025c1d6812f025200ac049412f8f0204b402741298d36024a08ac24528223ec2087c59d1f2e00ca086c5bb211649bc09441098ed21dac00d40438086379a03dc009022a2c62011c04d003a0d8c011810b00c20aec9118411014e082c119807b02dd041e2ce92f880a3002414c8b568067013400e8061020216e42ce85cb0066495c92a879b06fa07d499d4033809a00740308bd7006601449db92568067007403081010b72075c0269257026a056c019817482030074030804d0dae028207fc28f014103ee2d38229003211040c140f780122b449cb8bfc818b00249a640a180123f62046c0090f510206004937080fb00241008b6d068e29b2038c0c5019a036c6c0406780122f5414f8b30809b003c00e92ef00c100c600481c8801f078c02683ad0b3a060407b801d00c216e42e58f751eda00c4851800f00ce071437b81e123a201c4035805f230a1024196807d053e2cb45818b1106822cd203ecbd3163a08445e84071803a495c0304067809a003c2ce801d00c216e491a400f803a01840268031075a16742088f751eda3fac85185b923aa188c19a8767001e007403084ef08fe4b7420e807d05da11bc11380fe809b078c00483ad1eda01343958a9b003a01843ce8ea724ae503406980d71c02377402f820a809b00740308305246e04045eb820b075a3db4097925f24ae4f6422a401f8b2a089200ec01d0752007c03380498012007491d801f0a4a0124086916924460f2c7cb804d0ae60644856808101ea) (ReplayFast.packedGroup 6 0xf448e480b50d6a051439981dd0fa906ae0c680a8834306540e6418d879a0634033c19d003a037c36b8066831b16ec0c6923b032a076c0e6418d879a00cc0c6419d832a07ca0c6c195039a3dd4153899a83132b2455a84f515b9061e8ea852680f3057403c8b0314a62ad48ea802a801f48ec007417f82fe00245cd417f82fe07bc152417f83122ecc0bf83cd17520ee40c38595072e3ea41e98bab10024c0c43887e916b505fe1e6819502fe27520c4c2a5054e2afc8ea82b11761061e81a817f821e0a920bed3bb1809058e3a591db000505867808ef9085a3c220a7c14f059a0b1c0048100829f0e6c1a4800902ea04840ca93fd09ea3ea4400818704e221c42de87e902f215a49dd80b505761ccc0a390b6829307ec103804c80bb167480881812782017c846404981524c0c02483cb0292065402e82810b7a012c11241498eda042c97c811304ae0fa2024c0a926061db402481cd032a05241f4404981523dd40b08030802704fc0a780490026058a0b9c2a705ad058e0e69153026b099c028c2a71eea0b5a009c13f00920144149804d052600cc3c9840300260f7a07dc73301ea04d42a1407d82ce09549dd82a480a3012409f921101f501260a7820102c601f41158051009207a20b1c163029e08041b290170586008c14c81e882c706bc0a7820102c605cc1b093d7053a0b0a0b9c14f040201340d782a303d1058e0d782ad04b501468b481e30582068410882c28093012413486d700a1053e0a78009027e02360b180c5014205cc0b88331010205f40ca82a7011a4eec0f3417d856e0cc40b9803f029600542c185b701be055405e83bd0e7a0dac3c581cf02a105ce0549303032a158413a417184660a9c123416382c605c4017c02f246d05c6173811d01520dfc0ca812f825e04620b1c163032a3dd491b8259005e04ba0b1c2c702c505be108801482c7052c91b8bd705b2058c017940d02f6509205bc015016e05d20b1c14b02c605b62ab80de82c749442de821304620632062c29b054e07b2040c0c5010105860ca805482ab16f40f84151846a08dc12f81d0829f0024147825b066e0654054822b072606842db825b0e7a02d209fc00901b1020e0198267027e497c2ab826a808f01fc041804701c20bfa09fc233027e099c14d858304d504fe12b8007000a048c1018f7d015a03da091c12304cd04ee23b84cd092504be09f8014821715cc2ba813b006604bc024810b04d6359c0a781710415053e2d380f68277169c2d1804f04ce04ec0a4c25901ee497c091801505f204fe10881748277168c1f441399fe23fd209bc3cf21c104ce35a83d1034104be9118032824f3bcc77d84331b61049619b83430565048e119825b04ea0a4414d412187720efc0ba411f83e605741a18254802f0b3400b8270823b04dc18c411984b20a7c0c4405d8152065402e81cc81f70a4c01940ef9c8205546d840d181a2113c22684351b8503461708453087a3cb2065c34f0625031e21c93888187030c14685110d79030e14680c3088a10b46e140c39b7a10e478c40b58772109203ec2c7006501ee27e8503023501964038b3280bb4e8c19f403987f615f485040138746454c3c9803900264b340a740398072071c14c81c480730a740684013874616a440b9439284a003600e85cb0b720182004c3c5001216f40ff93a3223e4bbc1d18013278a003408c8097211205f200bc2c305760a4418c401380120834009801725de15840e64017801216f40ff820f041a048c0e5828304de1ff40cd401380120f142de818f027e4e8c1068123074609940be941f1af204e437a84f0801b00dc01a91168013048c030801d002e00240188013001a04cc15d4031859a0a6416b400d801a018400481230b06153401893030532091a018c2990395003603080170246160c18c93030a9a09c2004c01300c200741e283a3001217cc055839d031d00261e283a307ae018400e8f75039a005c00983c502460e8c0068009081e0b6407a874b00f6047c06b8d9280130e8c1e28013001a005c004800b01dd00261d183c5002600340538061003a005c091911d0ae644840fe941f05b203d43a580090185005e00983c50746005c75f8245001a02ac053807d040a082c052805c802f004c030801d078a048c1d187bd001a019400b92c5043e0e340ef854b050100360c1800d0ae64e8a00bd41f0026018400e8065007a005c9818105040a41d4065401780c200743de801306da019401e941f024600e40188231007e046c16c80f50e96087c00b807d050a08e431e80d71b2614a46e240658026018400e912103f2169c1644039a83e004c091803d00620b6407a874b007100c60098061003a0f141d1906b024a0814018814880730bc439586828027018400e83c502460e8c009821f03f2063c2b98fcf007a025c01c8fdd00ca06cc1c680a527ca4e6c03e81051f260a14178872b02c211a2032c061003a004c1e2818f0ae63f3c03280b10aae0732036c1ab032e08440e340658246018400e80650aae0b5a032c2990aae0b3201cc12300723dd4032806d02fe0a640ea406d824600e47ba806505560a8416a406580723dd4009821f00c2007409183a3071a077c10d82ab05ad00e6009821f078a063c2b98fcf012e07e401e83a3267600e4052824500f900e609183c5031e0e8c10f85732676)))) (q (q (ReplayFast.packedGroup 6 0x13941e5801124b61fdc01f40278322063c1c7800b0a69009600d849f0956000c00085bd004a194c20d8034804b1a64016805880370024012803b0036000c00084e50ce2009a012c03b025600fc012836e8023004400281310379009e8988e3d1fc1006e01d8027000600041e580ad02560104004803f0b761664845803921361d2c0c780a507e6002c1e5818f01e2000c00084e50172060439583830a0a0e3c253847b00b6194c32c801a807f004c3b6803e808304ac013800906dd00fe0298070807702b412b40358006000401a84e5064e095a01ac03504ad009e001800109ca1974013835b04ad00b60848786804f000c00084e5008200ec348800300021394020803b0b321734367865d0df600fc030874b04f202f405d8289050e009c11b802d00c6069439d80e31e163b742fd94511dfd018e1e5852a80771b3c000865d0df61d2c13c803b01ea3c1c77f8f0b01c603342fd8e1728a20a2476e404180060004272865d004a00fe0428062804b000c00084e50cba1bec36086bf0dfe00241b5811127ce16ec05c400383d60024001842b08020f2c01292550111000e02080130eda009401f80bd07960024060836b01f602740348002813b50241b54041804a10ac1e580b3008202743a540b38796100404ec5bd0fee0024044c20906d50106009876d004a00fc05e80090f3a03041b5816b01f61f040948f450a52015a012c12b004a00fc05d80bd0076166427385cd022e069201dc00900a500960958041004a00fc05e842b012202249e0803b0962027405986f102c102ce1f680d51bea10dc6f8409d9ff60e1204acdf701aa3c1a033c0db019e37ca020c025007e02f4215809d008202548848ffb00ce1bf2020c0bb0796004c6bc876d00820bd40048070813b00942cc906280cf02f421583cb00ce442421181390df616f41c0869d07ae07d43ce4025804a139c009876d00121e72012c4e7007e02f4215809d004a1b5c07293c121f50276a208db680cf171c06380671df501c607a83a4807f04ac00483cb007e422c029403f879600fc1b5908b0092004a01fc15508560f2c01f85bb09ce064c03885f3205d00fe0aa80130eda00fa04cc09906a20d3419e89d28133032c4c24095824e49246d684391de101b6111832f0481018e23880d1000100fe3ce82ef004b03d478a4021848e13d40eb4019801e1db4009804500322f5c0108025014e0c42012c00f00322f5c01080410eda004c1e4908303150086020876d00260f241d8807b0ece04f40a380e10416025c04c803f07220094892906d0eda004c30592470d2e1bc41f581510f8601b200cc00f00620ec42d481830eda004c0a18005008a465c13f8407042e104a007c76d00260f241d885a900f61fc43c1800f24ba177400c80eb02860a5c814809500c613e4010870707660c9419592192285018e34e876d00261d9c9d686f70dde139404e806300be03fa04ec0010812020405084210a6601ac14a40958286001400885dd07920ec42be849d093606f40c9824f00d6017c1d9872d044e016e23680c30001006603d83b10fe2003c92e876d00260f24018876700b615f423e809521c2027414b80191ff203a415f819306560a1405f409d879202b40cf40958eda497c0094019852e0ec43f8925d0d3a1e0c00c900b04be12c437b84e500023fd4204405b8d3a0ec43f885a900f61d9c0ef85bd23ea1c1411484b30e59003e1d8876d002616a40078143027a109a007c00f07621a74018805b012a02f404e84e1258102763b6801307924daa04dc4090001016e3b691150025003e3b6801300b6003a018c1cd04ce00c416686b102e500c613c81cd1eea00c203ec135039901ee3b6801305720eac3b3807b049a01f490380e680fb1d9c03d8f9d075641cc1a985a9246e03649f9844280f70f2415c876700f648dc174811480f749443b383ab20e60f2403d8191031615cc0708099030501ee995809c80f30fc4000406788a210e477e40658ace0002007c14727b606fc0ec8f5280030024000825503de00040048bd1001e2f4c00082111639003e004800f000201940968ac880cb00240008bd117a6003c0dd87fd17b1003e000800904a90006000829f054e2a940008067001e06341e6859d021e266c33886910176045c55a826115b60c840c4400f80ca00041538ae28003019400080671eea300c0968b3504223032000cf750002019c1e6812d26f1000603381f70002003c0dc817e801f07dc0008067079a003c0e68337072e0634981863302f9000603383cd001e07341cb8001031a01e40bf833727762dd203cc00104a20ac414f80788003019c1e6810f031a0f3412582c700ce00042ce830a8003000403385bb058e165c27e8587075a3df40c2906b00f6084a032c07d079a019c0878393072a0ac404d81bb00c9026e0c6806723aa1e4455a899b069e092203ec3b9031a019c0dd8bd724a20b2c0bf8163288e1cf43ff80031f021e2403e82150a4d01f60dd818724a22f5c2dd859b0ece056c05990ef0136407203dc59d0b76046c03d810d03b605ec1be8feb2675019e1e6806707720f340548033023e07cc0a9839310221ffc7c084f502ba09b40b3807d239216dc0a393db028a1e2c17582f70e66150a0aec32d079a06ac0ae803306e20dac1c9819d09ea4ff413687ff1f020f240a381670b6e) (ReplayFast.packedGroup 6 0x5c014925f07d1006e00b80290036065492f8281004e012c06f401b80da005e0148023002600ac00b802d004600a4009802b002e0e6c00d80690335006e2c982fa802f005c0ca801b02e500b613b82610445005e3b6829f002d00ae009876d0046048c014c101004701ec00080230052012412d402981520004011807b032a012410040018012000200dcf75039a0654004801b01b1009e0188200800700240e68f750005005612c84cd0029007e0b484cd0485006e0178082800f001c18c400b82de0962003c1690eb6090a002c4e5000a00740e6925f0825001627284e9003a073426380130eda00140ca80070012096400a80f708ee0be43898174800f13942748005003a07340ca80130eda131c00380090105001e00e81cd032a002412c81cd032a00543ad8174800b13a400980a900360a7c02c84e900360f3400984e5000a013401a40058036001c27483cd000a197400983970152007402d876d0016165400f817102d20eb412281b7004e1bd418481a308d63ec4400870f0146029c412813b07de0f2c9a883af072203cc0d882f0804f0e5c37c8679261d007e27480a9003a006c02d8007003e004a003c4e900360f34054801d00b6004c27281cd055203140038595075a009c97a81a90e2e0e5c3b9887510f61fb43d782d106ee0f4a013c3cd000e004c33c83b90459006e00484e9015208cc0098717003a13940e6829b066209642ca876d021603dc8f783ad2371002e00486ef0dd2139427484c700161ad400e81cd003604640908029032a0a7c054831902f20e4c016401b803a073400d8195241a009a00dc0a9241a014c35a801b0456096c1c9813280371db401383970035009e07b802b0001006e15382ad07a2065c01581e680171ad427284e9003a0734009800b00360e6c013819905360654016c34307a1009e26384e909ca004c005801d039a006c01383310eda0dac9cf4029802a02dc8e74027803a07343b686b5019206540418259002a05d423b83bb06e9006e009801b000d002e27480130eda001437484e5003a0734054800b032a044c082810b0752060c0138055036a3dec23592d904160e1c03f944b060d009e17c820504ae0b2200dc6b5046605a40ca8337072e0f42005c0a9032a042c97c400785360acc0ca80a8800700fc12e82208003002c0018007003a006c0018007003a02240e684e700020ab415189990d420bf405780628007020400380030001006e4c382a7025a260a005c0010aae040a003c00105ce0c0c920400383660362000c001000600142748026800b000c04282e70102001c0168004800f3dd40e684f1011a065417c8082800b001c17380bd000e021417680a9000a3e6c0218d9905ce020412280030002002c0e6807506b2070c0e481ad01f20d04009400b83ca13940274005810202141768005075a02ac9e28042800f0b9c04082450851000e00182e701020914214800305ce02041228085000e0d9c3a6800a800f021400383f300f1002e042800707e6000c04082e706ce00b406b80dd079602946379364800f021400182ed01020b9c0038f9b007220ac0164007848a0bb4003800500521f842f74003810a000c043800b270200f2005c08506de000c02f808701be021404c807080070214035836f0076000c00d8159001635e2035c06b0b7202140e681f5011101ae042836f00d5022604482ad055e27c2035c00301be021404c806a8113102c4c740798132000c04e8e6680e31d2c39d8e17019a3c1a035c74b0e763c1a01ec08501320dbc06f874b0e760252016c01d01520d9a001c01d01b6037404c8d988003007403c80910006073402b8001005a00741b7402d813a3662000c01d06de02840008027811204b401640018122007400181cd00ae01e46cc80c91b02024c0009083007a009a000c0a10b7601e4048801d0006073402b8d99012603246c08097025a489499780bf1b4e0df41c3806b06f636bc6d680011b661bb437982731b6a4c0c03840a189da000e0018f750101027606b80dd1b61000e00e836f0006022404880790162010c049c0d701a635ea014c03900520d9a001c01d06de024c920807909ce02440018038812701e42738091003a0dbc05880388123007404c4079803a024201dc03b1afe032406e8d82807701cc01d407184fa01c403c8b1f055a2902047d227010b043c020c0850047008c020803280e301c414f82ad14890076180801c805b094c016401d803a023c0a4802305cd00460088318811f007400480a08113023c15682af05462b4a00ec0090dae007406f4085803a043c06f86d705cd013615480a906720ed41cb82430e2e01341e9821d100216243f583ad23721e92026c04d034100362ce800c80ef43142e5402d80ee00b41508a3c80ef00b4537407196420a74534406da4be092a020d16900810006218800080d30ce49dd4067848a110a031c0930d21016e092806c80b3053c18c401b803603ba02bc0770001010603d801d00ae488c92b86d7078100fe12e89f08077035c6bf403980ce4f7201ac259054e0782016c2ad055e0a74593402782ee05640e6401b82ca006a012c2d308e6000200dc1571b1d00460a782c28007002401280030b7600fc095801300920daa001c01b0956000c00084e520c6006c012849f09560f2c01380250012006c25480030002)) (q (ReplayFast.packedGroup 4 0x1a015c1bb000d00a61678006804f0fdc0034025a1de001a011d079000d00862dc8006803f16ec003401b8f2e001a00cc4e7000d005e2ce8006802b166c003401184160042009c46f013500467f580078012001c009876d0082005c1b5801500a64e7c0ca808300de004200bc023027d0056004807c801f3e24756809a80171e5408740078012005c03280d9001e005c029800700160654153829f002a037c2de8147216e1ccc1c980b50b6e05e40d981e6801f001c981800f02e100561538017032a001c98180d909ea0084007c1b30239002e00d8007260608cc00080d90cba003c3ce825b0e2e002c0238ddd002a04dc9e980de801703640028017000e002c9ed816c8017025c05d809f02ea409c005400f8002005c0a580d9000e003c00c8047025e02ec07e401981b2005c0a580190002197400280248037001c9818001002e052c06c807300ae001432e801b0032009200dc00101b2005c02b865d00e608cc12d871702da00563ce80d9000a001c2de8147216e009484783ff002a3d5a00bc017011e099a00bc007260600cc02881cc800f002406c8009004600a400b823b046609041dc8195000e006c00940078046005c01480270456003c00f8007036605c2013c023002e00a41208233032a0ee411d801b8466014c7d440178036) (q (ReplayFast.packedGroup 3 0x41400880a70aae019403082dd04ca107404583730015003e0158012800b000c3b3801502962f5c91b800523ee50e4076833508fe003a001c02b1eea004a000c0010005004e000815e801f007c2c3400d80021e6c013400780021e6a002d425000e0032000c023003e0064002801b002e00040048021004e00cc37b800f005a0094007801f0792497c0c78479062a004c7568238805b00240008017005a00bc033827b06d500961b581a705ca0fd4009400f847e003c11e4021806200dc38f94430049006e006801b0109002e0108140800f002c003403380ee001a006c00d000d00c602e8006805f041c003402d829a) (ReplayFast.packedGroup 1 0x74000800900ca000c0138007043205b2001c00d0006011400283ab00522f5c928800f005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33630 : (runProg 6 (evenMask 217) (s33630,get4 s33630 0) p33630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h60 h63 h64 h78 h79 h80 h88 h103 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z994 24),(R Z5021 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1751,Z5757,Z1751,Z1751⟩,⟨(R u49 Z2526 49),(R Z7035 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z181,Z3882,Z181,Z181⟩,⟨Z1161,Z5384,Z1161,Z1161⟩,⟨Z1924,Z6052,Z1924,Z1924⟩,⟨Z2749,(R Z7453 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u78 Z486 78),Z4404,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1374,Z5510,Z1374,Z1374⟩,⟨(R u109 Z2121 109),Z6396,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R Z7704 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4716,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1486 93),Z5623,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6737,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1017,Z5043,Z1017,Z1017⟩,⟨(R Z1812 u103 103),(R Z5791 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),(R Z7169 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4108,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5419,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1962,Z6136,Z1962,Z1962⟩,⟨Z2776,(R Z7484 u80 80),Z2776,Z2776⟩⟩,⟨⟨Z528,Z4500,Z528,Z528⟩,⟨Z1407,Z5535,Z1407,Z1407⟩,⟨Z2187,Z6516,Z2187,Z2187⟩,⟨Z2989,Z7744,Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4959,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),Z5657,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),Z6795,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,Z5331,Z1042,Z1042⟩,⟨(R u44 Z1829 44),(R Z5826 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2612 113),Z7345,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4296,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1293 93),Z5448,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1996,Z6220,Z1996,Z1996⟩,⟨Z2820,Z7533,Z2820,Z2820⟩⟩,⟨⟨Z554,Z4554,Z554,Z554⟩,⟨Z1424,(R Z5560 u103 103),Z1424,Z1424⟩,⟨(R Z2238 u108 108),Z6584,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3012 63),(R Z7793 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z927,Z4979,Z927,Z927⟩,⟨(R u93 Z1580 93),(R Z5683 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u44 Z2453 44),Z6848,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z5357,Z1114,Z1114⟩,⟨Z1856,Z5968,Z1856,Z1856⟩,⟨(R Z2676 u124 124),(R Z7421 u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z406,Z4352,Z406,Z406⟩,⟨Z1344,Z5469,Z1344,Z1344⟩,⟨Z2051,(R Z6320 u80 80),Z2051,Z2051⟩,⟨(R u24 Z2856 24),(R Z7596 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4624 u103 103),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1451,Z5593,Z1451,Z1451⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z6672 u64 64),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R u60 Z3067 60),(R Z7845 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z969,Z4998,Z969,Z969⟩,⟨(R (R Z1658 u80 80) u88 88),Z5720,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R Z6886 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,Z5025,Z998,Z998⟩,⟨Z1762,(R Z5763 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2530 49),(R Z7078 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3886,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1193,(R Z5392 u103 103),Z1193,Z1193⟩,⟨Z1937,Z6072,Z1937,Z1937⟩,⟨Z2757,(R (R Z7460 u64 64) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z496 78),Z4426,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1383,Z5515,Z1383,Z1383⟩,⟨(R u44 Z2150 44),Z6416,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2933 113),(R Z7711 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z768 79),Z4945,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 Z1492 93),Z5632,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R Z6749 u80 80),Z2329,Z2329⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1024,Z5052,Z1024,Z1024⟩,⟨(R Z1817 u103 103),Z5798,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),(R Z7199 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u78 Z282 78),Z4262,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u24 Z1216 24),Z5424,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1969,Z6160,Z1969,Z1969⟩,⟨Z2781,(R (R Z7488 u64 64) u80 80),Z2781,Z2781⟩⟩,⟨⟨(R Z538 u15 15),Z4520,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1411,Z5540,Z1411,Z1411⟩,⟨(R u44 Z2198 44),(R Z6529 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2994 u124 124),(R Z7762 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z883,Z4964,Z883,Z883⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5663,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6815,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3320⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨(R u93 Z1077 93),Z5335,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1833 44),Z5839,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2616 113),(R Z7397 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),Z4314,(R u24 (R u8 Z361 8) 24),(R u24 (R u8 Z361 8) 24)⟩,⟨Z1321,Z5454,Z1321,Z1321⟩,⟨Z2032,Z6252,Z2032,Z2032⟩,⟨(R (R Z2837 u103 103) u127 127),Z7542,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z562,Z4564,Z562,Z562⟩,⟨(R u60 Z1429 60),Z5567,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u44 Z2243 44),(R Z6600 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7806,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z932,Z4984,Z932,Z932⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5694,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6857,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5366,Z1140,Z1140⟩,⟨(R Z1865 u108 108),Z5988,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2680 u124 124),(R Z7438 u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4370,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z5477,Z1349,Z1349⟩,⟨Z2073,(R Z6340 u80 80),Z2073,Z2073⟩,⟨Z2869,Z7625,Z2869,Z2869⟩⟩,⟨⟨Z594,Z4652,Z594,Z594⟩,⟨(R Z1461 u124 124),Z5601,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2297 45),(R Z6688 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7852 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z980,(R Z5004 u103 103),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5727 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6938 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1002 24),(R Z5031 u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1786,Z5769,Z1786,Z1786⟩,⟨(R u113 Z2550 113),Z7099,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z193 u72 72),Z4066,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1198 u88 88),Z5399,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1943,Z6092,Z1943,Z1943⟩,⟨Z2768,(R Z7466 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z501,Z4454,Z501,Z501⟩,⟨Z1389,Z5522,Z1389,Z1389⟩,⟨Z2170,Z6436,Z2170,Z2170⟩,⟨(R u60 Z2947 60),Z7730,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4950,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5639,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2334 45),Z6776,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,Z5317,Z1031,Z1031⟩,⟨Z1821,Z5805,Z1821,Z1821⟩,⟨(R u49 Z2588 49),Z7259,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z293 78),Z4274,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5429,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1973,Z6180,Z1973,Z1973⟩,⟨Z2785,Z7498,Z2785,Z2785⟩⟩,⟨⟨(R u79 Z543 79),Z4530,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1416,Z5546,Z1416,Z1416⟩,⟨Z2209,Z6548,Z2209,Z2209⟩,⟨(R Z2998 u124 124),Z7772,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z906,Z4969,Z906,Z906⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5668,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6831,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,Z5341,Z1095,Z1095⟩,⟨Z1837,Z5853,Z1837,Z1837⟩,⟨Z2651,(R Z7405 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u8 Z366 8),Z4328,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1329,Z5459,Z1329,Z1329⟩,⟨Z2038,Z6284,Z2038,Z2038⟩,⟨Z2841,Z7552,Z2841,Z2841⟩⟩,⟨⟨(R u44 Z569 44),Z4576,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u60 Z1433 60),Z5573,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6620,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R Z3051 u127 127),Z7813,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z941,Z4989,Z941,Z941⟩,⟨(R u24 Z1623 24),Z5708,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6872,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),Z5373,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1869 u108 108),Z6008,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2713 113),(R Z7442 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4382,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5488,Z1356,Z1356⟩,⟨(R (R Z2080 u72 72) u103 103),Z6352,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2877,Z7688,Z2877,Z2877⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4668,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1465 u124 124),Z5606,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6701,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z985,Z5008,Z985,Z985⟩,⟨Z1723,Z5734,Z1723,Z1723⟩,⟨(R u113 Z2517 113),Z6983,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1007 24),Z5037,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1791,Z5775,Z1791,Z1791⟩,⟨(R u113 Z2554 113),Z7148,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4096,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5406,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1950,Z6116,Z1950,Z1950⟩,⟨Z2772,(R Z7477 u80 80),Z2772,Z2772⟩⟩,⟨⟨Z505,Z4476,Z505,Z505⟩,⟨Z1396,Z5527,Z1396,Z1396⟩,⟨(R Z2183 u108 108),Z6496,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z2962 60),Z7735,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u8 Z797 8),Z4955,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u29 Z1505 29),Z5648,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R Z6782 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),Z5323,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1825,(R Z5819 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2602 113),(R Z7298 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z316,(R Z4281 u103 103),Z316,Z316⟩,⟨(R u93 Z1281 93),Z5437,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1984,Z6200,Z1984,Z1984⟩,⟨(R u63 Z2796 63),Z7522,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z547,Z4538,Z547,Z547⟩,⟨(R u60 Z1420 60),Z5553,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2234,Z6564,Z2234,Z2234⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7786 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z922,Z4973,Z922,Z922⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5675,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2409 109),Z6839,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3366⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1106 24),Z5346,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1848,Z5902,Z1848,Z1848⟩,⟨Z2666,(R Z7412 u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u8 Z371 8),Z4336,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1335,(R Z5465 u103 103),Z1335,Z1335⟩,⟨Z2044,(R Z6300 u80 80),Z2044,Z2044⟩,⟨(R u24 Z2847 24),(R Z7565 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u44 Z578 44),Z4604,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1444,Z5587,Z1444,Z1444⟩,⟨(R u44 Z2253 44),Z6656,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z7817 u64 64),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z960,(R Z4994 u103 103),Z960,Z960⟩,⟨(R Z1654 u88 88),Z5715,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2505 49),(R Z6880 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3501⟩⟩,⟨⟨⟨Z165,Z3878,Z165,Z165⟩,⟨Z1148,Z5378,Z1148,Z1148⟩,⟨(R u45 Z1886 45),Z6024,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2734,(R Z7447 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z475,(R Z4392 u103 103),Z475,Z475⟩,⟨Z1360,Z5495,Z1360,Z1360⟩,⟨(R u45 Z2089 45),Z6380,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2888 u88 88),(R Z7696 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4696,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),Z5612,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),(R Z6716 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3195⟩,⟨⟨(R u24 Z990 24),Z5014,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1735,Z5741,Z1735,Z1735⟩,⟨Z2522,(R Z6991 u64 64),Z2522,Z2522⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z995 24),Z5022,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1759,Z5759,Z1759,Z1759⟩,⟨(R u49 Z2527 49),(R Z7069 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z183,Z3883,Z183,Z183⟩,⟨Z1167,Z5385,Z1167,Z1167⟩,⟨Z1930,Z6060,Z1930,Z1930⟩,⟨Z2750,(R Z7455 u80 80),Z2750,Z2750⟩⟩,⟨⟨Z488,Z4406,Z488,Z488⟩,⟨Z1377,Z5511,Z1377,Z1377⟩,⟨(R u109 Z2122 109),(R Z6400 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z7706,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4937,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1488 93),(R Z5626 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6740,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3208⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨Z1018,Z5045,Z1018,Z1018⟩,⟨(R Z1813 u103 103),(R Z5792 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,Z7170,Z2574,Z2574⟩⟩,⟨⟨Z247,Z4114,Z247,Z247⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5420,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1963,Z6140,Z1963,Z1963⟩,⟨Z2777,(R (R Z7485 u64 64) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R Z534 u15 15),Z4514,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1408,Z5536,Z1408,Z1408⟩,⟨(R Z2188 u108 108),Z6520,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2990,(R Z7747 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4960,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5658,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6798,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R Z5332 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R Z5828 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z7390,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z358 8),Z4300,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u93 Z1299 93),Z5449,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1999,Z6224,Z1999,Z1999⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7538 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4556,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1425,(R Z5561 u103 103),Z1425,Z1425⟩,⟨(R Z2239 u108 108),Z6588,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u63 Z3018 63),Z7794,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z928,Z4980,Z928,Z928⟩,⟨(R u93 Z1581 93),Z5688,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2459 u64 64),Z6850,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,Z5358,Z1127,Z1127⟩,⟨Z1857,(R Z5972 u80 80),Z1857,Z1857⟩,⟨Z2677,(R (R Z7422 u64 64) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z408 1),Z4354,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,Z5471,Z1345,Z1345⟩,⟨Z2067,(R Z6328 u80 80),Z2067,Z2067⟩,⟨(R u24 Z2859 24),Z7597,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4632 u103 103),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1453,Z5594,Z1453,Z1453⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6676,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7846,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z970,Z5000,Z970,Z970⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5723,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6932 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,Z5027,Z999,Z999⟩,⟨Z1763,(R Z5764 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2531 49),(R Z7080 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3946,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1195 u88 88),(R Z5393 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1940,Z6080,Z1940,Z1940⟩,⟨Z2762,(R Z7462 u80 80),Z2762,Z2762⟩⟩,⟨⟨(R u78 Z497 78),Z4432,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1384,Z5516,Z1384,Z1384⟩,⟨(R u44 Z2151 44),Z6420,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2934 113),Z7721,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4946,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1493 93),Z5633,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z6753,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z5313,Z1025,Z1025⟩,⟨Z1818,Z5800,Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R Z7200 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z290 78),Z4266,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5425,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1970,Z6164,Z1970,Z1970⟩,⟨Z2782,Z7490,Z2782,Z2782⟩⟩,⟨⟨(R u79 Z539 79),(R Z4522 u103 103),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1412,(R Z5543 u103 103),Z1412,Z1412⟩,⟨(R u44 Z2199 44),(R Z6532 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2995 u124 124),Z7764,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z894,Z4966,Z894,Z894⟩,⟨(R u93 Z1533 93),Z5665,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z6816,Z2382,Z2382⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z5336,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5841,Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R Z7398 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z362 8),Z4318,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1322,(R Z5456 u103 103),Z1322,Z1322⟩,⟨Z2033,Z6256,Z2033,Z2033⟩,⟨(R (R Z2838 u103 103) u127 127),Z7543,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z565,Z4566,Z565,Z565⟩,⟨Z1430,Z5568,Z1430,Z1430⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6608,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7809,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z933,Z4985,Z933,Z933⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5698,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6859,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,Z5367,Z1141,Z1141⟩,⟨(R Z1866 u108 108),Z5992,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2681,(R Z7439 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),Z4374,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R Z5481 u103 103),Z1353,Z1353⟩,⟨(R Z2077 u103 103),(R Z6341 u80 80),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2871,Z7628,Z2871,Z2871⟩⟩,⟨⟨Z599,Z4656,Z599,Z599⟩,⟨(R Z1462 u124 124),Z5602,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2299 45),Z6692,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z981,Z5005,Z981,Z981⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5730 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6943 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,(R Z5032 u103 103),Z1003,Z1003⟩,⟨Z1787,Z5770,Z1787,Z1787⟩,⟨(R u113 Z2551 113),(R Z7106 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z4070,Z194,Z194⟩,⟨(R Z1199 u88 88),Z5401,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1946,Z6096,Z1946,Z1946⟩,⟨Z2769,(R (R Z7467 u64 64) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u78 Z502 78),Z4456,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1391,(R Z5524 u103 103),Z1391,Z1391⟩,⟨Z2179,Z6440,Z2179,Z2179⟩,⟨Z2952,(R Z7731 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4952,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1501 29),Z5641,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),Z6777,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,(R Z5319 u103 103),Z1035,Z1035⟩,⟨Z1822,Z5807,Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z7285,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z296 u72 72),Z4276,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u24 Z1223 24),Z5432,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1975,Z6184,Z1975,Z1975⟩,⟨Z2786,Z7514,Z2786,Z2786⟩⟩,⟨⟨(R u79 Z544 79),Z4532,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u60 Z1417 60),Z5547,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2229,Z6552,Z2229,Z2229⟩,⟨Z2999,Z7773,Z2999,Z2999⟩⟩,⟨⟨Z907,Z4970,Z907,Z907⟩,⟨Z1553,Z5670,Z1553,Z1553⟩,⟨(R u45 Z2393 45),Z6833,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1096 24),Z5342,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u44 Z1838 44),Z5855,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2660,(R Z7406 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u24 (R u8 Z367 8) 24),Z4330,(R u24 (R u8 Z367 8) 24),(R u24 (R u8 Z367 8) 24)⟩,⟨Z1330,Z5460,Z1330,Z1330⟩,⟨(R u8 Z2039 8),Z6288,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2843,Z7559,Z2843,Z2843⟩⟩,⟨⟨Z573,Z4584,Z573,Z573⟩,⟨Z1440,Z5575,Z1440,Z1440⟩,⟨(R u44 Z2249 44),Z6624,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u60 Z3054 60),(R Z7814 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z957,Z4991,Z957,Z957⟩,⟨(R Z1629 u64 64),(R Z5709 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2490 49),Z6876,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3496⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨(R Z1145 u88 88),(R Z5374 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1870 u108 108),Z6012,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2714 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4384,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,Z5489,Z1357,Z1357⟩,⟨(R (R Z2081 u72 72) u103 103),Z6360,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2878,Z7689,Z2878,Z2878⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4676,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),Z5608,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6704,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z986,Z5010,Z986,Z986⟩,⟨Z1729,Z5736,Z1729,Z1729⟩,⟨(R u113 Z2518 113),Z6984,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1008 24),Z5038,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1799,Z5784,Z1799,Z1799⟩,⟨(R u113 Z2555 113),Z7150,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4100,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1205 24),Z5408,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1954,Z6120,Z1954,Z1954⟩,⟨Z2773,(R Z7480 u80 80),Z2773,Z2773⟩⟩,⟨⟨Z509,Z4492,Z509,Z509⟩,⟨Z1400,Z5528,Z1400,Z1400⟩,⟨(R Z2184 u108 108),Z6500,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2965,(R Z7740 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R Z800 u14 14) u15 15),Z4956,(R (R Z800 u14 14) u15 15),(R (R Z800 u14 14) u15 15)⟩,⟨(R u29 Z1507 29),Z5653,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),(R Z6785 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1039,Z5328,Z1039,Z1039⟩,⟨(R u44 Z1826 44),(R Z5821 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2603 113),(R Z7305 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4286,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1286 93),Z5438,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1987,Z6204,Z1987,Z1987⟩,⟨(R u63 Z2807 63),Z7523,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z548,Z4540,Z548,Z548⟩,⟨Z1421,Z5554,Z1421,Z1421⟩,⟨Z2235,(R Z6568 u64 64),Z2235,Z2235⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7789,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z923,Z4974,Z923,Z923⟩,⟨(R u29 Z1564 29),Z5676,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6840,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1107 24),Z5347,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1850,Z5956,Z1850,Z1850⟩,⟨Z2667,(R Z7415 u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4338 u103 103),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1336,Z5466,Z1336,Z1336⟩,⟨(R u8 Z2045 8),(R Z6308 u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u24 Z2850 24),Z7582,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z579,Z4606,Z579,Z579⟩,⟨Z1445,Z5588,Z1445,Z1445⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6660,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R u60 Z3061 60),Z7834,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z962,Z4995,Z962,Z962⟩,⟨(R Z1655 u80 80),(R Z5717 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),Z6881,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3503⟩⟩,⟨⟨⟨Z175,Z3879,Z175,Z175⟩,⟨(R u24 Z1154 24),Z5380,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1905 109),(R Z6028 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2736,(R Z7450 u80 80),Z2736,Z2736⟩⟩,⟨⟨(R Z481 u14 14),Z4394,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1362,Z5497,Z1362,Z1362⟩,⟨(R u45 Z2090 45),Z6384,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2889 u88 88),Z7697,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u78 Z714 78),Z4702,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5613,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2318 109),Z6720,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3196⟩,⟨⟨Z991,Z5015,Z991,Z991⟩,⟨Z1736,Z5743,Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z7003,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z996 24),Z5023,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1760,(R Z5761 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2528 49),(R Z7071 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z187,Z3884,Z187,Z187⟩,⟨Z1186,Z5386,Z1186,Z1186⟩,⟨Z1931,Z6064,Z1931,Z1931⟩,⟨Z2754,(R Z7458 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z491 78),Z4408,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1380,(R Z5513 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2128 109),Z6408,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),Z7709,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4940,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1489 93),(R Z5627 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6745,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1019,Z5047,Z1019,Z1019⟩,⟨(R Z1814 u103 103),Z5796,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,(R Z7191 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z263 8),Z4254,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u24 Z1214 24),Z5421,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1966,Z6148,Z1966,Z1966⟩,⟨Z2778,(R Z7486 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z536,Z4516,Z536,Z536⟩,⟨Z1409,Z5537,Z1409,Z1409⟩,⟨Z2189,Z6524,Z2189,Z2189⟩,⟨Z2991,(R Z7758 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4961,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1530 93),Z5659,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),Z6803,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),Z5333,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R Z5830 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z7393,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4306,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1304,Z5450,Z1304,Z1304⟩,⟨Z2001,Z6228,Z2001,Z2001⟩,⟨(R Z2835 u127 127),Z7540,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4558 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u60 Z1426 60),(R Z5562 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2240 u108 108),Z6592,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3045,(R Z7796 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z930,Z4982,Z930,Z930⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5689,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2469,Z6854,Z2469,Z2469⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,Z5363,Z1128,Z1128⟩,⟨Z1860,Z5976,Z1860,Z1860⟩,⟨(R Z2678 u124 124),(R Z7435 u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4356,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1347,(R Z5473 u103 103),Z1347,Z1347⟩,⟨Z2068,(R Z6332 u80 80),Z2068,Z2068⟩,⟨Z2867,Z7599,Z2867,Z2867⟩⟩,⟨⟨(R u44 Z585 44),(R Z4636 u103 103),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1456,Z5599,Z1456,Z1456⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6680,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z7847 u64 64),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z971,Z5002,Z971,Z971⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5725 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6933 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1000 24),(R Z5029 u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1765,(R Z5766 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2532 49),(R (R Z7081 u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z191,Z4058,Z191,Z191⟩,⟨(R Z1196 u88 88),Z5397,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1941,Z6084,Z1941,Z1941⟩,⟨Z2763,(R Z7464 u80 80),Z2763,Z2763⟩⟩,⟨⟨(R u78 Z498 78),Z4442,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1385,Z5519,Z1385,Z1385⟩,⟨(R u44 Z2152 44),Z6428,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2942,Z7724,Z2942,Z2942⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4947,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1495 93),Z5634,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),(R Z6764 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,Z5314,Z1029,Z1029⟩,⟨Z1819,Z5802,Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z7207,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z291 78),Z4270,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5426,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1971,(R Z6168 u64 64),Z1971,Z1971⟩,⟨Z2783,Z7493,Z2783,Z2783⟩⟩,⟨⟨Z541,(R Z4524 u103 103),Z541,Z541⟩,⟨Z1413,Z5544,Z1413,Z1413⟩,⟨Z2204,Z6536,Z2204,Z2204⟩,⟨(R Z2996 u124 124),Z7770,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z904,Z4967,Z904,Z904⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5666,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2383 45),Z6829,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),Z5338,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1835 44),Z5843,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2626,(R Z7400 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4322,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1323,Z5457,Z1323,Z1323⟩,⟨(R u8 Z2034 8),Z6260,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7544,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z567,Z4568,Z567,Z567⟩,⟨(R u60 Z1431 60),Z5570,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u44 Z2246 44),Z6612,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3049 u124 124),Z7810,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z934,Z4986,Z934,Z934⟩,⟨Z1606,Z5700,Z1606,Z1606⟩,⟨(R Z2485 u80 80),Z6861,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),Z5368,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1867,Z5996,Z1867,Z1867⟩,⟨(R u49 Z2682 49),(R Z7440 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4376,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R Z5482 u103 103),Z1354,Z1354⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6344 u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2872,(R Z7629 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z605,Z4660,Z605,Z605⟩,⟨(R Z1463 u124 124),Z5603,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2301 45),Z6696,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3158⟩,⟨⟨Z982,Z5006,Z982,Z982⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5732,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6944 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,(R Z5034 u103 103),Z1004,Z1004⟩,⟨Z1788,Z5772,Z1788,Z1788⟩,⟨(R u113 Z2552 113),Z7120,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z218,Z4078,Z218,Z218⟩,⟨Z1200,Z5403,Z1200,Z1200⟩,⟨Z1947,(R Z6100 u64 64),Z1947,Z1947⟩,⟨Z2770,(R Z7475 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z503 78),Z4462,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1394,Z5525,Z1394,Z1394⟩,⟨Z2181,Z6444,Z2181,Z2181⟩,⟨(R u60 Z2958 60),(R Z7732 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u8 Z794 8),Z4953,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u29 Z1502 29),Z5643,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),(R Z6779 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),Z5321,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z1823 44),Z5809,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2590 49),Z7290,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z4277,Z300,Z300⟩,⟨Z1254,Z5433,Z1254,Z1254⟩,⟨Z1976,Z6192,Z1976,Z1976⟩,⟨Z2787,Z7516,Z2787,Z2787⟩⟩,⟨⟨(R u79 Z545 79),Z4534,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1418,Z5549,Z1418,Z1418⟩,⟨Z2231,Z6556,Z2231,Z2231⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7775 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z920,(R Z4971 u103 103),Z920,Z920⟩,⟨(R u29 Z1554 29),Z5673,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6835,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1101,Z5343,Z1101,Z1101⟩,⟨Z1845,Z5858,Z1845,Z1845⟩,⟨Z2661,(R Z7408 u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4332,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1331,Z5462,Z1331,Z1331⟩,⟨(R u8 Z2040 8),(R Z6292 u64 64),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u24 Z2844 24),Z7562,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4592 u103 103),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1441,Z5577,Z1441,Z1441⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6625 u64 64),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7815,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z958,Z4992,Z958,Z958⟩,⟨Z1639,Z5712,Z1639,Z1639⟩,⟨(R u49 Z2491 49),(R Z6877 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3876,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1146,Z5375,Z1146,Z1146⟩,⟨Z1871,Z6016,Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R Z7444 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4386,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨(R Z2082 u72 72),Z6364,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2880,Z7691,Z2880,Z2880⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4680,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1469 29),(R Z5609 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),(R Z6708 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z988,Z5012,Z988,Z988⟩,⟨Z1733,Z5738,Z1733,Z1733⟩,⟨(R u113 Z2519 113),Z6986,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,Z5040,Z1009,Z1009⟩,⟨Z1800,(R Z5789 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2556 113),Z7165,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4102,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5410,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1957,Z6128,Z1957,Z1957⟩,⟨Z2774,(R Z7481 u80 80),Z2774,Z2774⟩⟩,⟨⟨Z512,Z4496,Z512,Z512⟩,⟨Z1403,Z5532,Z1403,Z1403⟩,⟨(R Z2185 u108 108),Z6504,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2978,Z7742,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4957,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),(R Z5655 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6791 u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1040 u88 88),Z5329,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 Z1827 44),(R Z5823 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2604 113),(R (R Z7306 u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4288,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1287 93),Z5441,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1989,Z6212,Z1989,Z1989⟩,⟨Z2810,(R Z7530 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u79 Z550 79),Z4546,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u60 Z1422 60),Z5555,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2236 u108 108),Z6572,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7790 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z924,Z4975,Z924,Z924⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5681 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6842,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3410⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1108 24),Z5352,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1851,Z5960,Z1851,Z1851⟩,⟨Z2673,(R Z7417 u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u24 (R u8 Z373 8) 24),Z4346,(R u24 (R u8 Z373 8) 24),(R u24 (R u8 Z373 8) 24)⟩,⟨Z1337,Z5467,Z1337,Z1337⟩,⟨(R u8 Z2046 8),(R Z6312 u80 80),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2852,Z7586,Z2852,Z2852⟩⟩,⟨⟨(R u44 Z580 44),Z4608,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1447,Z5591,Z1447,Z1447⟩,⟨(R u44 Z2255 44),Z6664,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7835,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z967,Z4996,Z967,Z967⟩,⟨(R (R Z1656 u80 80) u88 88),Z5718,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R Z6882 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3505⟩⟩,⟨⟨⟨Z176,Z3880,Z176,Z176⟩,⟨(R u24 Z1155 24),(R Z5382 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1906 109),Z6036,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,(R Z7451 u80 80),Z2742,Z2742⟩⟩,⟨⟨Z483,Z4396,Z483,Z483⟩,⟨Z1368,Z5499,Z1368,Z1368⟩,⟨(R u109 Z2110 109),Z6388,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2891 u88 88),Z7699,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4704,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1484 93),Z5618,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6723,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3202⟩,⟨⟨Z992,Z5016,Z992,Z992⟩,⟨Z1737,Z5745,Z1737,Z1737⟩,⟨(R u49 Z2524 49),Z7029,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,Z5024,Z997,Z997⟩,⟨Z1761,(R Z5762 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2529 49),(R Z7074 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3885,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1190,Z5388,Z1190,Z1190⟩,⟨Z1936,Z6068,Z1936,Z1936⟩,⟨Z2756,(R Z7459 u80 80),Z2756,Z2756⟩⟩,⟨⟨(R u78 Z492 78),Z4414,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1382,Z5514,Z1382,Z1382⟩,⟨Z2136,Z6412,Z2136,Z2136⟩,⟨(R u113 Z2928 113),Z7710,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z767 79),Z4941,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1490 93),(R Z5630 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6746,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5049,Z1023,Z1023⟩,⟨Z1815,Z5797,Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R Z7192 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z281 78),Z4258,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5422,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1968,Z6156,Z1968,Z1968⟩,⟨Z2780,(R (R Z7487 u64 64) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R Z537 u15 15),Z4518,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1410,Z5538,Z1410,Z1410⟩,⟨(R u44 Z2197 44),Z6528,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2993 u124 124),Z7761,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4962,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),Z5661,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6807,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),Z5334,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1832 44),Z5838,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2615 113),Z7395,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4308,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1307,Z5452,Z1307,Z1307⟩,⟨Z2030,(R Z6232 u64 64),Z2030,Z2030⟩,⟨(R Z2836 u103 103),Z7541,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4560 u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u60 Z1428 60),Z5566,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2241,Z6596,Z2241,Z2241⟩,⟨(R (R Z3046 u124 124) u127 127),Z7805,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z931,(R Z4983 u103 103),Z931,Z931⟩,⟨(R u93 Z1590 93),Z5693,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2475,(R Z6855 u64 64),Z2475,Z2475⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1131,Z5364,Z1131,Z1131⟩,⟨Z1863,Z5980,Z1863,Z1863⟩,⟨(R Z2679 u124 124),(R Z7436 u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z429,Z4362,Z429,Z429⟩,⟨Z1348,Z5476,Z1348,Z1348⟩,⟨Z2070,(R Z6336 u80 80),Z2070,Z2070⟩,⟨Z2868,(R Z7604 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z593,(R Z4644 u103 103),Z593,Z593⟩,⟨Z1460,(R Z5600 u103 103),Z1460,Z1460⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6684,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7848 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z979,Z5003,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5726 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6935 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1001 24),(R Z5030 u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1770,Z5768,Z1770,Z1770⟩,⟨(R u113 Z2549 113),Z7087,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z192 u72 72),Z4062,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1197 u88 88),Z5398,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1942,Z6088,Z1942,Z1942⟩,⟨Z2764,(R Z7465 u80 80),Z2764,Z2764⟩⟩,⟨⟨Z499,Z4452,Z499,Z499⟩,⟨Z1388,Z5521,Z1388,Z1388⟩,⟨Z2156,Z6432,Z2156,Z2156⟩,⟨Z2946,Z7725,Z2946,Z2946⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4948,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1497 93),Z5638,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z6771,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,Z5316,Z1030,Z1030⟩,⟨(R u44 Z1820 44),Z5803,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2587 49),Z7257,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z292,Z4273,Z292,Z292⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5427,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1972,(R Z6176 u80 80),Z1972,Z1972⟩,⟨Z2784,Z7495,Z2784,Z2784⟩⟩,⟨⟨Z542,Z4528,Z542,Z542⟩,⟨Z1414,Z5545,Z1414,Z1414⟩,⟨Z2207,Z6540,Z2207,Z2207⟩,⟨Z2997,Z7771,Z2997,Z2997⟩⟩,⟨⟨Z905,Z4968,Z905,Z905⟩,⟨(R u93 Z1535 93),Z5667,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2384 45),Z6830,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1091,Z5340,Z1091,Z1091⟩,⟨(R u44 Z1836 44),Z5845,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2628,(R Z7403 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4326,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1327,Z5458,Z1327,Z1327⟩,⟨(R u8 Z2037 8),Z6272,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2840,(R Z7545 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z568,Z4574,Z568,Z568⟩,⟨(R u60 Z1432 60),Z5572,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u44 Z2247 44),Z6616,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7811 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z936,Z4987,Z936,Z936⟩,⟨(R u24 Z1620 24),Z5703,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6862 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),Z5369,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1868 u108 108),Z6000,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2708 113),(R Z7441 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4378,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5483 u103 103),Z1355,Z1355⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z6348 u64 64) u80 80),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2874,(R Z7631 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R Z612 u80 80),Z4666,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1464 u124 124),Z5604,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2305 45),(R Z6700 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z983,Z5007,Z983,Z983⟩,⟨Z1712,Z5733,Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z6951,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1006 24),Z5036,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1789,Z5774,Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z7126,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4084,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1202 24),Z5404,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1948,Z6108,Z1948,Z1948⟩,⟨Z2771,(R Z7476 u80 80),Z2771,Z2771⟩⟩,⟨⟨(R u78 Z504 78),Z4470,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1395,Z5526,Z1395,Z1395⟩,⟨Z2182,(R Z6448 u64 64),Z2182,Z2182⟩,⟨(R u60 Z2959 60),Z7733,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u8 Z795 8),Z4954,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u29 Z1504 29),Z5645,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),(R Z6780 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1037 u88 88),Z5322,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1824,(R Z5818 u103 103),Z1824,Z1824⟩,⟨(R u49 Z2591 49),(R Z7291 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z310 8),Z4280,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 Z1255 29),Z5436,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1983,Z6196,Z1983,Z1983⟩,⟨(R u63 Z2795 63),(R Z7521 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z546,Z4536,Z546,Z546⟩,⟨Z1419,Z5552,Z1419,Z1419⟩,⟨Z2232,Z6560,Z2232,Z2232⟩,⟨(R u60 Z3002 60),Z7782,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z921,Z4972,Z921,Z921⟩,⟨(R u29 Z1555 29),Z5674,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6838 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1102,Z5345,Z1102,Z1102⟩,⟨Z1847,Z5864,Z1847,Z1847⟩,⟨Z2664,(R Z7409 u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z4334,(R u24 (R u8 Z370 8) 24),(R u24 (R u8 Z370 8) 24)⟩,⟨Z1333,Z5464,Z1333,Z1333⟩,⟨(R u8 Z2043 8),(R Z6296 u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2846,Z7564,Z2846,Z2846⟩⟩,⟨⟨(R u44 Z575 44),Z4602,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1442,Z5579,Z1442,Z1442⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z6628 u64 64),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R u60 Z3056 60),(R Z7816 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z959,Z4993,Z959,Z959⟩,⟨(R (R Z1653 u80 80) u88 88),Z5713,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2494 49),Z6879,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3877,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1147 u88 88),Z5376,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1873 45),Z6020,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,(R Z7445 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z459,(R Z4390 u103 103),Z459,Z459⟩,⟨Z1359,Z5494,Z1359,Z1359⟩,⟨(R u45 Z2084 45),Z6368,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2883,Z7694,Z2883,Z2883⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4694,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z5610,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z6712 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3183 u61 61)⟩,⟨⟨Z989,(R Z5013 u103 103),Z989,Z989⟩,⟨Z1734,Z5739,Z1734,Z1734⟩,⟨(R u113 Z2521 113),Z6990,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1013,Z5042,Z1013,Z1013⟩,⟨Z1801,(R Z5790 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2557 113),Z7168,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5418,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1960,Z6132,Z1960,Z1960⟩,⟨Z2775,(R (R Z7482 u64 64) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z522,Z4498,Z522,Z522⟩,⟨Z1406,Z5533,Z1406,Z1406⟩,⟨(R Z2186 u108 108),Z6512,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2979,Z7743,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4958 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),Z5656,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1041 u88 88),Z5330,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1828,(R Z5824 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z7312,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4294,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),Z5444,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1994,Z6216,Z1994,Z1994⟩,⟨Z2817,Z7531,Z2817,Z2817⟩⟩,⟨⟨(R u79 Z551 79),Z4548,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u60 Z1423 60),(R Z5559 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2237 u108 108),Z6580,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3009 60),Z7792,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z926,Z4977,Z926,Z926⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5682 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2435,(R Z6847 u64 64),Z2435,Z2435⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1111 24),(R Z5355 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1854,Z5964,Z1854,Z1854⟩,⟨(R Z2675 u124 124),(R Z7420 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 Z375 8),Z4350,(R u8 Z375 8),(R u8 Z375 8)⟩,⟨Z1343,Z5468,Z1343,Z1343⟩,⟨(R u8 Z2050 8),(R Z6316 u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u24 Z2853 24),Z7589,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u44 Z581 44),Z4614,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1450,Z5592,Z1450,Z1450⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6668,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7844,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z968,Z4997,Z968,Z968⟩,⟨(R (R Z1657 u80 80) u88 88),Z5719,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R Z6883 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3506⟩⟩,⟨⟨⟨Z177,Z3881,Z177,Z177⟩,⟨(R u24 Z1158 24),Z5383,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1920 u103 103),Z6048,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2748,(R (R Z7452 u64 64) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R Z485 u14 14),Z4402,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1369,Z5501,Z1369,Z1369⟩,⟨(R u109 Z2116 109),Z6392,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2892 u88 88),Z7703,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4714,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1485 93),Z5620,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R Z6733 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3206⟩,⟨⟨Z993,Z5019,Z993,Z993⟩,⟨Z1749,(R Z5753 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z7034,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33630 ok33630)
