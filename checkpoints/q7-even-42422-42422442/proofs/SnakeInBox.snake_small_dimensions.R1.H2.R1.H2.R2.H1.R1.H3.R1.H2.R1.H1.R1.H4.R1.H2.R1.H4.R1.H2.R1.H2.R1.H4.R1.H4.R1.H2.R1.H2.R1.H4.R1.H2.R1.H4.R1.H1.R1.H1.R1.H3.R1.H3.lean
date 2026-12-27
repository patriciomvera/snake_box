import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s33947 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 738672807629848598) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1135006070465912884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118210990497927) (lf 9371729702649489375262) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 698139315498287116) (lf 7986815079) (lf 7986815079))) (node (node (lf 1122313) (lf 3195235) (lf 140748628885542) (lf 1122313)) (node (lf 3154468903) (lf 963886874261880899) (lf 3154468903) (lf 3154468903)) (node (lf 130306960629957) (lf 9297978762848117375020) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 1130512369261789222) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724190736521) (lf 105564056191040) (lf 140753863868504) (lf 79724190736521)) (node (lf 65424767508503) (lf 1144009972528431150) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 7896161322331974303790) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783975) (lf 127553751547992) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220745) (lf 819741998096760862) (lf 1220745) (lf 1220745)) (node (lf 16980091053) (lf 7822194192156302082076) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 9371954901322555981888) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 738667310071709708) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1204359) (lf 3227973) (lf 9076861016248450646038) (lf 1204359)) (node (lf 7046897703) (lf 900825489529700416) (lf 7046897703) (lf 7046897703)) (node (lf 48933703852101) (lf 7822284265248361283614) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 1130537656284774412) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3309935) (lf 1153052357631524902) (lf 13624254603)) (node (lf 1071952929991475342) (lf 1144052854756982908) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130856783495310) (lf 8265060173910305767468) (lf 130856783495310) (lf 130856783495310)) (node (lf 17248919785) (lf 138001997414456) (lf 17248919785) (lf 17248919785))) (node (node (lf 46731190509587) (lf 138549405024380) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220062870) (lf 1135007171320184886) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761931) (lf 8265006135112823734324) (lf 761931) (lf 761931)) (node (lf 17249001705) (lf 1130537662727225452) (lf 17249001705) (lf 17249001705))) (node (node (lf 1302559) (lf 1134993975838007326) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 7084360458003596869660) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401323098192) (lf 9298113888429124780108) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3449251) (lf 9076861010750892507148) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 1062939679261130788) (lf 4630814725)) (node (lf 7181017131) (lf 1135012670153392192) (lf 7181017131) (lf 7181017131)) (node (lf 128106595131529) (lf 8265096195010743402526) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1130533258775068692) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293082253) (lf 3219847) (lf 134148203937848) (lf 95118293082253)) (node (lf 12148170899) (lf 774706006990356510) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158293) (lf 7527082325669036064814) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 107762542051396) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14295408773) (lf 819744752848519196) (lf 14295408773) (lf 14295408773)) (node (lf 1548443) (lf 963882480107700300) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 9298023804341949300790) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675216444) (lf 8560036922513145774088) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1843359) (lf 918841537910636588) (lf 1843359) (lf 1843359)) (node (lf 1630403) (lf 9298059818845317169180) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 9372081019704308629600) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 1153052356020912142) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3211609) (lf 1098968476817162276) (lf 2617368583)) (node (lf 7315234853) (lf 1008916280780783688) (lf 7315234853) (lf 7315234853)) (node (lf 15772246155) (lf 8264925065921484406828) (lf 15772246155) (lf 15772246155)) (node (lf 16980484325) (lf 137999715860516) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961448981879698046982) (lf 85771571191836) (lf 140750642413636) (lf 9961448981879698046982)) (node (lf 93091568025198314593337380) (lf 900814493138354220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 7822284274044454305838) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461525) (lf 1130531063107223622) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 6641539521041959993372) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 8265042170506912530496) (lf 15101304989) (lf 15101304989)) (node (lf 9445881521099734106334) (lf 8560181037701221892104) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1368227) (lf 1135002774548742190) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 7084324430306089467934) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 1130512367248523272) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 8560036929110215540756) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 747680007421476886) (lf 155655)) (node (lf 1035927981531652258) (lf 864791194952532022) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8486466154191170060422) (lf 7822230222052832739358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 747682759690207244) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004103) (lf 3342691) (lf 8560181054193896308774) (lf 13490004103)) (node (lf 7449468967) (lf 1135023665269669972) (lf 7449468967) (lf 7449468967)) (node (lf 1062962225558880396) (lf 7822284272944942678060) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089199) (lf 1044926383417786406) (lf 2089199) (lf 2089199))) (node (node (lf 79724123619464) (lf 109964250185800) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 918833289694380084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 9298122879135705120814) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 134148673929304) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286299) (lf 878307491057238046) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 9371720694350722990108) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 8265060189303468556360) (lf 14967038111) (lf 14967038111)) (node (lf 3162371) (lf 1153011673955860492) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3162439) (lf 747687703466000420) (lf 1335435)) (node (lf 860197) (lf 918839882200670272) (lf 860197) (lf 860197)) (node (lf 48933166948361) (lf 9371810767442782191646) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908967) (lf 738668412469018638) (lf 1908967) (lf 1908967))) (node (node (lf 1155085) (lf 3195253) (lf 1062957271447273528) (lf 1155085)) (node (lf 385069) (lf 774704907478728732) (lf 385069) (lf 385069)) (node (lf 1728595) (lf 8265096202707324796972) (lf 1728595) (lf 1728595)) (node (lf 17181819116) (lf 16845045816) (lf 17181819116) (lf 17181819116))) (node (node (lf 10182981046450943836164) (lf 139647641436227) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362543159) (lf 954868683783176256) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 9298059832039456702516) (lf 1810643) (lf 1810643)) (node (lf 17181884660) (lf 1108016360619688046) (lf 17181884660) (lf 17181884660))) (node (node (lf 10551960982613777399822) (lf 1144021518340046878) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325167) (lf 7822239228152575868956) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 9371909871923351961676) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 738668407972724750) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3260753) (lf 7305793448880598712356) (lf 13221568645)) (node (lf 11611234443) (lf 1144019866924638272) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 9298122870339612098590) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 85222217941014) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 3441021) (lf 140753326932024) (lf 112710479093893)) (node (lf 16308920467) (lf 864777999537930270) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 9297969756748374245422) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 1044942876092203076) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136348821) (lf 864776894858919964) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564827) (lf 963886878154211412) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 9298059833138968330294) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131228) (lf 74772159856648) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15100780689) (lf 1135014320024813612) (lf 15100780689) (lf 15100780689)) (node (lf 46734412161093) (lf 9298077833243826683932) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 698139315229851656) (lf 1990887) (lf 1990887)) (node (lf 3277079) (lf 6125057704176870785044) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 1062939679261392932) (lf 4765048839)) (node (lf 95119232770189) (lf 1144024267454660680) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 7084360466799689891884) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484269) (lf 1130533259848810532) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956871) (lf 107212988088350) (lf 1062958370958999622) (lf 9731956871)) (node (lf 134702322458773) (lf 1008900884195442732) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 9371810776238875213870) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1107994368239648838) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 1134996726765027356) (lf 12282159239) (lf 12282159239)) (node (lf 8389107765) (lf 7526983236581629083676) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 7896125303430559924288) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 140746615816200) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3557138469) (lf 864790095440904244) (lf 3557138469) (lf 3557138469)) (node (lf 8412634141899923931268) (lf 8264916051025648255006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 137997836812296) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 1098959680723943444) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 1044917583901818902) (lf 548883)) (node (lf 319525) (lf 954863187500105782) (lf 319525) (lf 319525)) (node (lf 57729259987013) (lf 9371756724247253647390) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 891797947766325260) (lf 16040927463) (lf 16040927463))) (node (node (lf 900799099506311300) (lf 3195245) (lf 1062940778772955174) (lf 900799099506311300)) (node (lf 61026049810447) (lf 1008923977362178134) (lf 61026049810447) (lf 61026049810447)) (node (lf 13624729743) (lf 9371810775139363586092) (lf 13624729743) (lf 13624729743)) (node (lf 140203773485231) (lf 1071947981182058534) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3422740499) (lf 116557896908835) (lf 3422740499) (lf 3422740499)) (node (lf 135801968418983) (lf 1135006071808557108) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 9372080992216517935150) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805995245751) (lf 1130533264412213352) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1286173) (lf 918841536971112478) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 7379481341585722294300) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 9298113886230101524552) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 1062926485121597452) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 9002758795676143108132) (lf 7158066364012550996100)) (node (lf 466953) (lf 954868679756505152) (lf 466953) (lf 466953)) (node (lf 57729796874249) (lf 8265042151815214858270) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 1062934733740933134) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887797121270128132100) (lf 3342709) (lf 1062958370958917688) (lf 9887797121270128132100)) (node (lf 1466419) (lf 864776900026302492) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 9298122878036193493036) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 138004547862584) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 878288799225069596) (lf 14295408787) (lf 14295408787)) (node (lf 1007677) (lf 1144019868133081152) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 8265105214304626065460) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 738665111048454152) (lf 1024123) (lf 1024123))) (node (node (lf 12819095695) (lf 864785690750451747) (lf 12819095695) (lf 12819095695)) (node (lf 1441187619047702584) (lf 7379562406379015110684) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843843) (lf 8265105231896812109908) (lf 843843) (lf 843843)) (node (lf 3178765) (lf 738668410120208398) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 8781532974780047196196) (lf 11074183301)) (node (lf 15771984011) (lf 918844280247222339) (lf 15771984011) (lf 15771984011)) (node (lf 7181279307) (lf 9372080983420424912926) (lf 7181279307) (lf 7181279307)) (node (lf 68726792233005) (lf 1130494776941264932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7526974222789667537028) (lf 3383707) (lf 891820484265033796) (lf 7526974222789667537028)) (node (lf 64325255864371) (lf 963857191340261406) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726246480931749908) (lf 7527091332868290822190) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664576213) (lf 1130537660042870852) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47830836371475) (lf 900827138327379996) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056371) (lf 1008923973939626070) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 8265096208204882935862) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 140746615619592) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1843393) (lf 810743593928343587) (lf 1843393) (lf 1843393)) (node (lf 97926681115943859833552900) (lf 8265105201110486532124) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1130494775062216712) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 738671708118220820) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 9076861023945032040484) (lf 13355786375)) (node (lf 130304812884109) (lf 954875276826345539) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162573) (lf 7896017206044386557996) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 140748495478820) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911371) (lf 95668451541038) (lf 9076861042636729712710) (lf 96217938911371)) (node (lf 1098977826827436180) (lf 819750799357165614) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426915254295) (lf 8265042160611307880494) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975162423) (lf 10402594896) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 118209782145171) (lf 1144000075715338268) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 9297870667660967264284) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 7896161332227578953792) (lf 1826911) (lf 1826911)) (node (lf 2105599) (lf 9076861008551869251592) (lf 2105599) (lf 2105599))) (node (node (lf 810742502000967812) (lf 918833290969448500) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027664485213765386246) (lf 6715398556030482104350) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676933) (lf 1062934733338279944) (lf 15906676933) (lf 15906676933)) (node (lf 3195179) (lf 1044916484390453268) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 891795195497594902) (lf 1204357)) (node (lf 466983) (lf 1135007169977540662) (lf 466983) (lf 466983)) (node (lf 44535120453641) (lf 8264961087021922041886) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 1044920335097200652) (lf 16577847527) (lf 16577847527))) (node (node (lf 5033287691) (lf 3211631) (lf 140748629147686) (lf 5033287691)) (node (lf 105015105872015) (lf 1135030262339436640) (lf 105015105872015) (lf 105015105872015)) (node (lf 130856783528134) (lf 9298059827641410191404) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114718383) (lf 140754334040102) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 117657408553027) (lf 14161207443) (lf 14161207443)) (node (lf 855784546461073558) (lf 918834389206007862) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691792317210438565960) (lf 7379562419573154644020) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 135805189939383) (lf 1108013059937321064) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663780156267462668) (lf 1008895937332641822) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341855) (lf 8264925057125391384604) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 9298167929425630068808) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3318163) (lf 891789697402585100) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 891802890870915108) (lf 1409392645)) (node (lf 10920940896786177097736) (lf 1008911880586788928) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 99135754527527676485861384) (lf 8265060166213724373022) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742795) (lf 85222083723284) (lf 7315742795) (lf 7315742795))) (node (node (lf 112710479093899) (lf 3309943) (lf 129749620490296) (lf 112710479093899)) (node (lf 3691405331) (lf 963856091828633628) (lf 3691405331) (lf 3691405331)) (node (lf 8929188018558074372242) (lf 9372080991117006307372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 17180876856) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 878297595318222876) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558540946620442) (lf 1008916277358231624) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 7379562420672666271798) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 747672308692598792) (lf 2056435) (lf 2056435))) (node (node (lf 12953313437) (lf 900814488306475052) (lf 12953313437) (lf 12953313437)) (node (lf 581699) (lf 8265006121918684200988) (lf 581699) (lf 581699)) (node (lf 942147) (lf 9372081013107238862932) (lf 942147) (lf 942147)) (node (lf 3244303) (lf 747675608838094862) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3408215) (lf 9076689887159191650340) (lf 1105927)) (node (lf 3020251149) (lf 963880277192015907) (lf 3020251149) (lf 3020251149)) (node (lf 15772262603) (lf 7379481350381815316524) (lf 15772262603) (lf 15772262603)) (node (lf 15906726061) (lf 891802896575283236) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980976582788) (lf 3539327) (lf 1044942872669454404) (lf 7527046286980976582788)) (node (lf 64325255864357) (lf 783720902826508332) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 9297978763947629002798) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549813) (lf 138001997496390) (lf 16980549813) (lf 16980549813))) (node (node (lf 10256777031044682629126) (lf 954848888547205148) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150015983770) (lf 1144037460319125600) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 9372080996614564446262) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902398014) (lf 8560172030501967134728) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 319523) (lf 878307492130979886) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 9372080982320913285148) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 882780302010253320) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 747678905762365460) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 1044926379994841126) (lf 11208417415)) (node (lf 1062952877763674252) (lf 1008918479804039244) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939107644646129676) (lf 7084369473998944649260) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438291503) (lf 137999849816102) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671480967) (lf 107214464483380) (lf 140753058463824) (lf 10671480967)) (node (lf 31339772796951) (lf 954858788178526254) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151126) (lf 7896125293534955274286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798700558169410289718) (lf 129752774836304) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026205551422750854) (lf 878297595452440606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 6715389547731715719196) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 8265105220901695832128) (lf 8523604055) (lf 8523604055)) (node (lf 17249067201) (lf 6125057699778824273932) (lf 17249067201) (lf 17249067201))) (node (node (lf 8412526040113556504708) (lf 963869282075697204) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 7822203200455068467230) (lf 14430052551) (lf 14430052551)) (node (lf 15369543845) (lf 140747891343368) (lf 15369543845) (lf 15369543845)) (node (lf 3195187) (lf 6125057705276382412822) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 738672808166719510) (lf 90117)) (node (lf 100617059360903) (lf 1144013269854748707) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503909063) (lf 7084360459103108497438) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 1130484879725854732) (lf 7047274567) (lf 7047274567))) (node (node (lf 1188989884648439812) (lf 3228003) (lf 882796792335859750) (lf 1188989884648439812)) (node (lf 3154468879) (lf 963886881576763476) (lf 3154468879) (lf 3154468879)) (node (lf 130305886822541) (lf 9371765739143089799212) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 91269867634726) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 105562780491840) (lf 140753998102616) (lf 9731956877)) (node (lf 65424633258007) (lf 819754097892048948) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 8265096203806836424750) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 138004279394392) (lf 17114783959) (lf 17114783959))) (node (node (lf 10067542152) (lf 878301993499017246) (lf 10067542152) (lf 10067542152)) (node (lf 16980091037) (lf 7895981168451274506268) (lf 16980091037) (lf 16980091037)) (node (lf 17114603743) (lf 9372081002112122585152) (lf 17114603743) (lf 17114603743)) (node (lf 17249050817) (lf 738667310608580620) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335431) (lf 3260741) (lf 747687701855387684) (lf 1335431)) (node (lf 7046750217) (lf 900825483422752832) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874309) (lf 7896071241543333707806) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1107962482402443276) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3342703) (lf 891820483057057848) (lf 11476787339)) (node (lf 1071961176664260750) (lf 1144052852273938499) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071978770662473870) (lf 9298077842039919706156) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140753462198504) (lf 10402529336) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 29139004465157) (lf 138548129792067) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 1144014370574942262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778267) (lf 9298023803242437673012) (lf 778267) (lf 778267)) (node (lf 17248985321) (lf 1108015261108060268) (lf 17248985321) (lf 17248985321))) (node (node (lf 10551816850382935736334) (lf 1135014319085289502) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292319) (lf 8264952078723155656732) (lf 12819292319) (lf 12819292319)) (node (lf 17248821471) (lf 9371900864724097204300) (lf 17248821471) (lf 17248821471)) (node (lf 3514795) (lf 6051198666989325418510) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 1098968476816965668) (lf 9463472261)) (node (lf 7181033515) (lf 1135012667535679552) (lf 7181033515) (lf 7181033515)) (node (lf 127556839325892) (lf 9298113863140357341214) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943819) (lf 1130537656821645332) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479126669) (lf 3375485) (lf 17180590136) (lf 112710479126669)) (node (lf 16308936883) (lf 783713206245113886) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 7822230230848925761582) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329169461) (lf 138001863278660) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295670933) (lf 819740898585133084) (lf 14295670933) (lf 14295670933)) (node (lf 2056381) (lf 1008918476381487180) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 9371810780636921724982) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050138345532) (lf 8707610875103090622472) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1286289) (lf 954857684640038947) (lf 1286289) (lf 1286289)) (node (lf 1663171) (lf 9371846795140289593372) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 17181139067) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 6051207677487115059220) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764852231) (lf 3277145) (lf 1107975676206120996) (lf 4764852231)) (node (lf 7315234829) (lf 1135017068199903304) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 9297942734051098345516) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 1044925283906158628) (lf 15906676941) (lf 15906676941))) (node (node (lf 1215997189164187654) (lf 107212853870620) (lf 9076861041537218084932) (lf 1215997189164187654)) (node (lf 93091568025198314593337364) (lf 918828891647868972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 7896071250339426730030) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664461493) (lf 1062958374113345606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546503) (lf 1008895937198424092) (lf 10671546503) (lf 10671546503)) (node (lf 8389140541) (lf 6715326497336932417564) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 9298059838636526469184) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106302) (lf 1153030365385375752) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1400995) (lf 1144021519413788718) (lf 1400995) (lf 1400995)) (node (lf 125907840311429) (lf 7379472335485979164702) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 85221278613512) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 891794094777892884) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548871) (lf 3506491) (lf 8560036930209727168534) (lf 548871)) (node (lf 1035923583015338118) (lf 900819991971561526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 7896017198347805163550) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1130494775330652172) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731907717) (lf 3211625) (lf 1153030367398641702) (lf 9731907717)) (node (lf 7449468943) (lf 1135023662652096579) (lf 7449468943) (lf 7449468943)) (node (lf 1062970472097464460) (lf 7896071249239915102252) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718383) (lf 1130531060959739942) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 112159850332195) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 954862086713409588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 9371909855430677545006) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577650871) (lf 17181139032) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302683) (lf 900806791725080606) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 6641611578635998052380) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 9371864833728054919240) (lf 2089183) (lf 2089183)) (node (lf 3187075) (lf 747674509326467084) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3211591) (lf 747687704002871332) (lf 1597579)) (node (lf 3825508361) (lf 918841539252813888) (lf 3825508361) (lf 3825508361)) (node (lf 57729259970569) (lf 7527172388865490616350) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 747682759824424974) (lf 15638257865) (lf 15638257865))) (node (node (lf 24740957888523) (lf 3228021) (lf 140750642249784) (lf 24740957888523)) (node (lf 4362461229) (lf 783712106733486108) (lf 4362461229) (lf 4362461229)) (node (lf 5839167571) (lf 9298113870836938735660) (lf 5839167571) (lf 5839167571)) (node (lf 17181819112) (lf 127553751547960) (lf 17181819112) (lf 17181819112))) (node (node (lf 10182981059645083369476) (lf 139651064135806) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543157) (lf 963875883037933632) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 9371846808334429126708) (lf 1810635) (lf 1810635)) (node (lf 16510779624) (lf 140753863925876) (lf 16510779624) (lf 16510779624))) (node (node (lf 10671546511) (lf 783720904101576748) (lf 10671546511) (lf 10671546511)) (node (lf 17114325151) (lf 8264961085922410414108) (lf 17114325151) (lf 17114325151)) (node (lf 827459) (lf 9298167931624653324364) (lf 827459) (lf 827459)) (node (lf 3211529) (lf 7231862345302922264590) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3293521) (lf 882795692287361060) (lf 10000375941)) (node (lf 15772000427) (lf 1144021520621748288) (lf 15772000427) (lf 15772000427)) (node (lf 127556839325832) (lf 9371909846634584522782) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792478765) (lf 882787998591647766) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552835717) (lf 3506557) (lf 140753461166136) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 900806796556959774) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 9371756733043346669614) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549875) (lf 1130531062973005892) (lf 16980549875) (lf 16980549875))) (node (node (lf 7822230220957683957892) (lf 878307490923020316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056383) (lf 1008922874427998292) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 7822338321638029361206) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131196) (lf 74772696727560) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15101075613) (lf 1144008874291871788) (lf 15101075613) (lf 15101075613)) (node (lf 97926681115943860034904130) (lf 9371864809538799108124) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 738675560167014408) (lf 1892547) (lf 1892547)) (node (lf 3293463) (lf 738671706507608084) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 140748494929956) (lf 9597689991)) (node (lf 130303739125925) (lf 1144024264971190339) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710733) (lf 7379508371979579588652) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906480301) (lf 1071946881670430756) (lf 15906480301) (lf 15906480301))) (node (node (lf 96217938927759) (lf 94568939913260) (lf 140750776565830) (lf 96217938927759)) (node (lf 846776247694688404) (lf 1135001673762045996) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106587159) (lf 7527172397661583638574) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975260759) (lf 140750776483867) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429642887) (lf 1134992876326379548) (lf 14429642887) (lf 14429642887)) (node (lf 4094009373) (lf 7822131141761518780444) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 8265060184905422045248) (lf 14832738461) (lf 14832738461)) (node (lf 17249067261) (lf 1044909887320686600) (lf 17249067261) (lf 17249067261))) (node (node (lf 88255274414894044026257412) (lf 864790088998453300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 9297933719155262193694) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1044920334828765192) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 140747420925972) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 1098960780235571222) (lf 77978150488493595035746308)) (node (lf 3825524773) (lf 954863182198366262) (lf 3825524773) (lf 3825524773)) (node (lf 40136939708425) (lf 7084369466302363254814) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 85221547048972) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3244397) (lf 140748629082150) (lf 1138699)) (node (lf 61026049777679) (lf 1135024764781297750) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845511) (lf 7527172396562072010796) (lf 16040845511) (lf 16040845511)) (node (lf 17114718439) (lf 1130534359494672422) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 116559172468820) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 1144013271063314484) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106603593) (lf 7822239241346715402292) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310323415) (lf 1071984265065775208) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10478164980977407000588) (lf 954852741804097566) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341879) (lf 7527055294175667142684) (lf 8523341879) (lf 8523341879)) (node (lf 53332690018385) (lf 9371900862525073948744) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260675) (lf 140746884055052) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3342663) (lf 9076545771971115532324) (lf 1089541)) (node (lf 860217) (lf 963875879145439267) (lf 860217) (lf 860217)) (node (lf 57730333745161) (lf 9298059819944828796958) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241481) (lf 140754333843470) (lf 15638241481) (lf 15638241481))) (node (node (lf 95117487743115) (lf 3211639) (lf 1098987168514752568) (lf 95117487743115)) (node (lf 3691421747) (lf 900805697045331996) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 9371909854331165917228) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 130852286480440) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626131) (lf 774708756574732316) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 918844284810657864) (lf 516123) (lf 516123)) (node (lf 1827019) (lf 9298167918430513791028) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 8560027915313891016712) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140077751713934) (lf 864785697394393132) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559293) (lf 7527136358968959959068) (lf 17248559293) (lf 17248559293)) (node (lf 843811) (lf 9298122900026426048596) (lf 843811) (lf 843811)) (node (lf 3244301) (lf 8560027918612425900046) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 891802891542118436) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 918844288233209928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996939) (lf 6641611587432091074604) (lf 5167996939) (lf 5167996939)) (node (lf 13429720636300764741676) (lf 90170355810340) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 8560181070686570725444) (lf 7527046280383705464964)) (node (lf 64324987412517) (lf 1008893187614048286) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 7822239238048180518958) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 1107993268728021060) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836371463) (lf 918820090991370268) (lf 47830836371463) (lf 47830836371463)) (node (lf 1400987) (lf 1135024763506229334) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 9298113876334496874550) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 7305793433487435923464) (lf 2089087) (lf 2089087))) (node (node (lf 1008911880251736208) (lf 819750800632234030) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 117111747322053) (lf 9371909845535072895004) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 85221278416904) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 738671708655091732) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 882796790993584166) (lf 10134610055)) (node (lf 846771849111306380) (lf 954875284275494988) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 8264952087519248678956) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 140748495216676) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480971) (lf 95667175841838) (lf 127550328864848) (lf 10671480971)) (node (lf 9002857884217955877012) (lf 864786795630952494) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003799) (lf 9298059828740921819182) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 16845045840) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488007) (lf 1144021518205829148) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559213) (lf 9371657643955939688476) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 8265096213702441074752) (lf 6510338135) (lf 6510338135)) (node (lf 17249067233) (lf 6051171644292049518604) (lf 17249067233) (lf 17249067233))) (node (node (lf 1026919682631049378) (lf 954862087988478004) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736542807803314182) (lf 7084333437505344225310) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 1130533257969762312) (lf 15906676901) (lf 15906676901)) (node (lf 3244331) (lf 140747421188116) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 8560181045397803286550) (lf 1335429)) (node (lf 319497) (lf 1144014371850010678) (lf 319497) (lf 319497)) (node (lf 57730333745223) (lf 9371765731446508404766) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 1130531059214909452) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 3244399) (lf 9003056034351061729318) (lf 5033517067)) (node (lf 131403384938639) (lf 1135030259721961539) (lf 131403384938639) (lf 131403384938639)) (node (lf 122059348295822) (lf 9371846803936382615596) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040960233) (lf 107762541953080) (lf 16040960233) (lf 16040960233))) (node (node (lf 7748434236364146507923) (lf 117660831580246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 954863186225037366) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549287205854937160) (lf 7527136372163099492404) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9372058511608756486326) (lf 140753058619496) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10537312397) (lf 1008893184392585246) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 9297942725255005323292) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 9371954905720602493000) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326211) (lf 76971720179724) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 90165322645540) (lf 4630618117)) (node (lf 1400875) (lf 1008911876090257472) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 9298077834343338311710) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 137998641856532) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835723) (lf 3342711) (lf 134148203872312) (lf 112711552835723)) (node (lf 7717969971) (lf 1008892088102420508) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 6715425586424339398702) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 17181925432) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147990677) (lf 810737553593761820) (lf 12147990677) (lf 12147990677)) (node (lf 1564861) (lf 1135017066924834888) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 7527136373262611120182) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 7231871349203642138632) (lf 2056427) (lf 2056427))) (node (node (lf 15100797085) (lf 900827139401121836) (lf 15100797085) (lf 15100797085)) (node (lf 614467) (lf 9298023790048298139676) (lf 614467) (lf 614467)) (node (lf 548899) (lf 9298167937122211463254) (lf 548899) (lf 548899)) (node (lf 3326223) (lf 1153012773601722382) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 1153030367264423972) (lf 1543577607)) (node (lf 7315234859) (lf 963880282359513160) (lf 7315234859) (lf 7315234859)) (node (lf 13758980235) (lf 7527055302971760164908) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 1130512369127571492) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 98966985793588) (lf 140750642348100) (lf 1171471)) (node (lf 64325255864341) (lf 810742500590780460) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 9371765740242601426990) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 108862053744710) (lf 16443547861) (lf 16443547861))) (node (node (lf 10256777044238822162438) (lf 954870333855924252) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548349) (lf 1144052853481914492) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 7527172407557188288576) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544365527102) (lf 1153029265873731592) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 352291) (lf 1008901984982138926) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 6420241643651337650206) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 1130511267736879112) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 7231871355800711905300) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 1062940778772758566) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 1135019264605519939) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 7379517379178834346028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648378493627318318) (lf 882796796832153638) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 11745222791) (lf 100066498052150) (lf 1108015258624950352) (lf 11745222791)) (node (lf 34638441930775) (lf 963865987433283630) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 8265060175009817395246) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783987) (lf 17181139024) (lf 17114783987) (lf 17114783987))) (node (node (lf 1237141) (lf 810737553727979550) (lf 1237141) (lf 1237141)) (node (lf 12685058205) (lf 7084324429206577840156) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 9298122889031309770816) (lf 6376054815) (lf 6376054815)) (node (lf 2105597) (lf 738667308461096972) (lf 2105597) (lf 2105597))) (node (node (lf 1368103) (lf 1008905283517022260) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 7895990176750040891422) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 140746616168456) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277107) (lf 738672806019235862) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 8560027923010472411158) (lf 155653)) (node (lf 127005875364007) (lf 1144013272338382900) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430036103) (lf 7379508364282998194206) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 738675560435449868) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731907719) (lf 3260771) (lf 1153029267886997542) (lf 9731907719)) (node (lf 7449468971) (lf 1008922875703066708) (lf 7449468971) (lf 7449468971)) (node (lf 1062970472097464516) (lf 7379562415175108132908) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958119) (lf 91269867700262) (lf 1958119) (lf 1958119))) (node (node (lf 9731956873) (lf 107215269789760) (lf 9076861061328427384936) (lf 9731956873)) (node (lf 65424633159703) (lf 864790094165835828) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951430) (lf 9298113871936450363438) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783927) (lf 129752774836312) (lf 17114783927) (lf 17114783927))) (node (node (lf 237595) (lf 864780749256523806) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 8264916049926136627228) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 7822338331533634011208) (lf 1827031) (lf 1827031)) (node (lf 2105569) (lf 8560027917512914272268) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1597575) (lf 3293509) (lf 7231871364596804927524) (lf 1597575)) (node (lf 466981) (lf 900827140743299136) (lf 466981) (lf 466981)) (node (lf 44535120437257) (lf 8265006123018195828766) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 140746884603916) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3482023) (lf 107757508788280) (lf 13624270987)) (node (lf 1071961176664227982) (lf 1144052856904466556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 9371864818334892130348) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753462198504) (lf 16844980280) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 46731190509573) (lf 138551552508028) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558581) (lf 900825488254632000) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 9371810779537410097204) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140753999134952) (lf 1130538762238869612) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10551960965571011592206) (lf 1144003926154002462) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325175) (lf 9371756723147742019612) (lf 17114325175) (lf 17114325175)) (node (lf 17248821469) (lf 8265105227498765598796) (lf 17248821469) (lf 17248821469)) (node (lf 3547567) (lf 6051207674188580175886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 1107975676205924388) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1135014321366990912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514207752328) (lf 9371900839435329765406) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943787) (lf 1130493676490096662) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552868493) (lf 3391869) (lf 140753058463800) (lf 112711552868493)) (node (lf 12282388627) (lf 810734804009386014) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 7896017207143898185774) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781798484) (lf 107762542116932) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 99516339626117) (lf 878301993364799516) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 1135019265948090444) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 7896107283534492270646) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 1153012773199069192) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1581213) (lf 954857684640227372) (lf 1581213) (lf 1581213)) (node (lf 1728707) (lf 7822338307344378200092) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 698134917183275016) (lf 1876131) (lf 1876131)) (node (lf 3162391) (lf 6124994653782087483412) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617434119) (lf 3293529) (lf 140748494864420) (lf 2617434119)) (node (lf 59926403915789) (lf 1135017065582231619) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 9371729710346070769708) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 1130531060825522212) (lf 15906676909) (lf 15906676909))) (node (node (lf 96216999387275) (lf 89620802043934) (lf 108857557385286) (lf 96216999387275)) (node (lf 93091568025196665124454420) (lf 954857688666898476) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 8265006131814288850990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 1130533262130511942) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282224791) (lf 1008892084880957468) (lf 12282224791) (lf 12282224791)) (node (lf 4094074925) (lf 7084261378811794538524) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 9371846814931498893376) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099733975230) (lf 74772696924168) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1466531) (lf 819754099167117364) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 7822194193255813709854) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 137997836746760) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 81369766494228) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 8707610882799672016918) (lf 155659)) (node (lf 1035927981061849222) (lf 900827140072210486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 8264952079822667284510) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 85221546852364) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004101) (lf 3260777) (lf 91265371340838) (lf 13490004101)) (node (lf 25841409253391) (lf 1144030862041055299) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 8265006130714777223212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958063) (lf 1062940781927301158) (lf 1958063) (lf 1958063))) (node (node (lf 1543675923) (lf 112159850332227) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 963869285968166964) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 9298167915131978907694) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310421719) (lf 17180876888) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269907) (lf 900827138461597726) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 6715398554930970476572) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 7896161336625625464904) (lf 1826975) (lf 1826975)) (node (lf 3195139) (lf 882782497342423052) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3227975) (lf 8560036937906308562980) (lf 1335443)) (node (lf 7046897701) (lf 954868679756480547) (lf 7046897701) (lf 7046897701)) (node (lf 57730333810761) (lf 7822320294045380313118) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257865) (lf 85221681070094) (lf 15638257865) (lf 15638257865))) (node (node (lf 24740957888517) (lf 3277173) (lf 108857557303352) (lf 24740957888517)) (node (lf 532527) (lf 810733704497758236) (lf 532527) (lf 532527)) (node (lf 14430150867) (lf 9371900847131911159852) (lf 14430150867) (lf 14430150867)) (node (lf 17181802728) (lf 138004279394360) (lf 17181802728) (lf 17181802728))) (node (node (lf 10537312403) (lf 734173611149213724) (lf 10537312403) (lf 10537312403)) (node (lf 516157) (lf 1008911879311720512) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 8265060178308352278580) (lf 2056413) (lf 2056413)) (node (lf 17181884648) (lf 8707493781512778776584) (lf 17181884648) (lf 17181884648))) (node (node (lf 12819095703) (lf 810742501865848876) (lf 12819095703) (lf 12819095703)) (node (lf 9371810785588483047582) (lf 9297978754052024352796) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876647) (lf 9371954907919625748556) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 7305649321597894688782) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 882795692824231972) (lf 11074117765)) (node (lf 11745452171) (lf 918844280247222307) (lf 11745452171) (lf 11745452171)) (node (lf 127556839309448) (lf 9298167906335885885470) (lf 127556839309448) (lf 127556839309448)) (node (lf 68726792429645) (lf 1130531059885998102) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112711552966797) (lf 3539325) (lf 140753863868472) (lf 112711552966797)) (node (lf 1482805) (lf 918821195066474526) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 7084369475098456277038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662549) (lf 1062957274601717828) (lf 16443662549) (lf 16443662549))) (node (node (lf 1237015) (lf 900809546141335580) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 1135023663994601556) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 8265060179407863906358) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345000124) (lf 1044909887320424456) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1581201) (lf 1144008871808360492) (lf 1581201) (lf 1581201)) (node (lf 97926681079912863791333380) (lf 9298113862040845713436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1130493675550572552) (lf 1892515) (lf 1892515)) (node (lf 3326231) (lf 7231862348601457147924) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 9076843009546522525732) (lf 10134560903)) (node (lf 130303739125901) (lf 1144024269602144328) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 7527082324569524437036) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 1130537657895387172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671497359) (lf 94567664214060) (lf 1044943972181147718) (lf 10671497359)) (node (lf 1098981675319574692) (lf 1144008873016803372) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426915254343) (lf 7822320302841473335342) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975260727) (lf 140750776918086) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14429905047) (lf 1135014318951071772) (lf 14429905047) (lf 14429905047)) (node (lf 8389107757) (lf 7895918118056491204636) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 9298077853035035983936) (lf 16980353181) (lf 16980353181)) (node (lf 17249067261) (lf 140746615881736) (lf 17249067261) (lf 17249067261))) (node (node (lf 99517413499013) (lf 900818892459933748) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 9371720695450234617886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 1044909888595886088) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 891794095449096212) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 140747555143702) (lf 1106053)) (node (lf 2617548809) (lf 1008906378532118582) (lf 2617548809) (lf 2617548809)) (node (lf 48933703852103) (lf 7527091324072197799966) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 85221547114508) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3309933) (lf 1044926379995103270) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 1135024762163740739) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966907023) (lf 7822320301741961707564) (lf 14966907023) (lf 14966907023)) (node (lf 140203773452463) (lf 1130537658029604902) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161191059) (lf 116557896908867) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 864791193677463606) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 7896026217641687826484) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310323383) (lf 1130534363923857512) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478164998020038606868) (lf 954849988058832926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 7822203199355556839452) (lf 4228243487) (lf 4228243487)) (node (lf 53332555800657) (lf 8265105225299742343240) (lf 53332555800657) (lf 53332555800657)) (node (lf 3285391) (lf 882782498684698636) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3375433) (lf 1153012775078117412) (lf 872488965)) (node (lf 860169) (lf 963875879145463872) (lf 860169) (lf 860169)) (node (lf 99135164195684672269221896) (lf 9371846796239801221150) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908937) (lf 1130493676355878932) (lf 1908937) (lf 1908937))) (node (node (lf 112709673787531) (lf 3252619) (lf 140750776483896) (lf 112709673787531)) (node (lf 3557187603) (lf 918820095554846748) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 9298167914032467279916) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 138005084799032) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670547) (lf 878296495806578716) (lf 117108525670547) (lf 117108525670547)) (node (lf 1007679) (lf 954873081829687368) (lf 1007679) (lf 1007679)) (node (lf 2056415) (lf 9371954894725486215220) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 8707601867903835865096) (lf 2072827) (lf 2072827))) (node (node (lf 1302685) (lf 878307491996762156) (lf 1302685) (lf 1302685)) (node (lf 140750441922748) (lf 7822284264148849655836) (lf 140750441922748) (lf 140750441922748)) (node (lf 942187) (lf 9298167936022699835476) (lf 942187) (lf 942187)) (node (lf 3162383) (lf 8781388847497343172622) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 891802892078989348) (lf 13221798021)) (node (lf 1417261) (lf 954873077803057219) (lf 1417261) (lf 1417261)) (node (lf 12175328511995280900106) (lf 6715398563727063498796) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16980484331) (lf 137999715598372) (lf 16980484331) (lf 16980484331))) (node (node (lf 7527046286980976582794) (lf 3441023) (lf 1153030369411907652) (lf 7527046286980976582794)) (node (lf 64324987412501) (lf 1134993977180651550) (lf 64324987412501) (lf 64324987412501)) (node (lf 117112149942421) (lf 7896026214343152943150) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549861) (lf 140750642700356) (lf 16980549861) (lf 16980549861))) (node (node (lf 47832447049751) (lf 918841536836894748) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 1144031962760986710) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 9298167919530025418806) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529118) (lf 882780299124572168) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1335331) (lf 864786790262095907) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 9298167905236374257692) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 137997836550152) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 8560027921910960783380) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 891803990382542886) (lf 11208351879)) (node (lf 1062952877763674276) (lf 963882476215304259) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 9297969755648862617644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 140754334023716) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 98966986424372) (lf 129749620555856) (lf 11745222795)) (node (lf 1098981675319459988) (lf 900815592649981998) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103367511432038939215151174) (lf 9371846805035894243374) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798732086116386390102) (lf 127553751547984) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118208171532423) (lf 774708756708950046) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559197) (lf 6420241642551826022428) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 9298113881832055013440) (lf 8523620447) (lf 8523620447)) (node (lf 17249067201) (lf 1153002877862707212) (lf 17249067201) (lf 17249067201))) (node (node (lf 1026915284114751620) (lf 954862082686738484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 7379481342685233922078) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 1071941932593037320) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 1153049057888632852) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1044917583902081046) (lf 1597573)) (node (lf 860199) (lf 1144014369366499382) (lf 860199) (lf 860199)) (node (lf 48933166964745) (lf 7379562407478526738462) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 1062934733606715404) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3260783) (lf 1153049059096592422) (lf 9597722763)) (node (lf 855780147877691534) (lf 1144037461594194016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130855441318030) (lf 7822338316140471222316) (lf 130855441318030) (lf 130855441318030)) (node (lf 17248936173) (lf 138001863180344) (lf 17248936173) (lf 17248936173))) (node (node (lf 1220629) (lf 123154966773827) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 963870385479794742) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549291054346977352) (lf 7822284277342989189172) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 17249001717) (lf 140754334580840) (lf 17249001717) (lf 17249001717))) (node (node (lf 14832345229) (lf 1008913529518686238) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 9371729701549977747484) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 9372081006510169096264) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 140746884251660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 90165859516452) (lf 2483200005)) (node (lf 3154485291) (lf 1008913531800387648) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 9371864810638310735902) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960523) (lf 1130511268542185492) (lf 7449960523) (lf 7449960523))) (node (node (lf 95117487743109) (lf 3449251) (lf 17180524600) (lf 95117487743109)) (node (lf 92487031301390908245950482) (lf 1134992877669023772) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610195) (lf 7084360467899201519662) (lf 64327403610195) (lf 64327403610195)) (node (lf 9224480056519836713138) (lf 891820488761327684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295474325) (lf 810733699330375708) (lf 14295474325) (lf 14295474325)) (node (lf 1548467) (lf 1144024266179592264) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 7822284278442500816950) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 747672310303211528) (lf 2072701) (lf 2072701))) (node (node (lf 1302673) (lf 918828887084204067) (lf 1302673) (lf 1302673)) (node (lf 680003) (lf 9371810766343270563868) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 9371954913417183887446) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 140747018272782) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 90165859713060) (lf 4764803079)) (node (lf 59926403964941) (lf 963880277192015939) (lf 59926403964941) (lf 59926403964941)) (node (lf 1925323) (lf 7822203208151649861676) (lf 1925323) (lf 1925323)) (node (lf 139104127639725) (lf 90170356006948) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603750411) (lf 116559171977283) (lf 1044942872669519940) (lf 25840603750411)) (node (lf 64324987297813) (lf 819749699845537836) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 7379562416274619760686) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547829) (lf 138001997561926) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 963859940924637212) (lf 10671546515) (lf 10671546515)) (node (lf 4362575925) (lf 6346391615862070296604) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 7822320312737077985344) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 891787498379329544) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 417827) (lf 1008901980485607470) (lf 417827) (lf 417827)) (node (lf 125907571875973) (lf 6641602572536254922782) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 891797947497889800) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 747678907372978196) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 1098969576328593446) (lf 13356032135)) (node (lf 1062952877763625100) (lf 1144026463994478659) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 7822239236948668891180) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 1130511269750145062) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745353871) (lf 100065222352950) (lf 140753058463832) (lf 11745353871)) (node (lf 31339772698647) (lf 1008901983707070510) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 9298077843139431333934) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 17180876880) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659209) (lf 810734798842003486) (lf 10134659209) (lf 10134659209)) (node (lf 16980091061) (lf 7379472334386467536924) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 9371909865326282195008) (lf 8523603999) (lf 8523603999)) (node (lf 17249050849) (lf 7231862344203410636812) (lf 17249050849) (lf 17249050849))) (node (node (lf 3691372583) (lf 1008905279020490804) (lf 3691372583) (lf 3691372583)) (node (lf 13490512007) (lf 8264925058224903012382) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 140754333794312) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 7231862349700968775702) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 747680005273993238) (lf 548869)) (node (lf 819750800901554310) (lf 1144013269854871604) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503777927) (lf 7527082316872943042590) (lf 15503777927) (lf 15503777927)) (node (lf 7986864231) (lf 1130493675819008012) (lf 7986864231) (lf 7986864231))) (node (node (lf 110510650499207) (lf 3309923) (lf 891803991590617126) (lf 110510650499207)) (node (lf 3154436111) (lf 1008922871206674499) (lf 3154436111) (lf 3154436111)) (node (lf 990904631520952460) (lf 7527136367765052981292) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 137999850078246) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 109960827043907) (lf 9076870070726705397868) (lf 9731940489)) (node (lf 93694038668630720082395158) (lf 900818891184865332) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917328870719638) (lf 9371900848231422787630) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 138004547862616) (lf 16577781975) (lf 16577781975))) (node (node (lf 253979) (lf 864777994370547742) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 9297933718055750565916) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 7896125307828606435400) (lf 17114587351) (lf 17114587351)) (node (lf 2105537) (lf 8707601870102859120652) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1204363) (lf 3342661) (lf 7305658340891777351716) (lf 1204363)) (node (lf 303113) (lf 918839888039215168) (lf 303113) (lf 303113)) (node (lf 57730333745221) (lf 9298023791147809767454) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621353597059760200) (lf 738668406630473742) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7453250302387237781643) (lf 3178869) (lf 107758045659192) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 711654512695427100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 184723389907016) (lf 7896161321232462676012) (lf 184723389907016) (lf 184723389907016)) (node (lf 15973843176) (lf 10402594872) (lf 15973843176) (lf 15973843176))) (node (node (lf 46732801187861) (lf 139648916652158) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 918839886764146752) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 8265042163909842763828) (lf 1827037) (lf 1827037)) (node (lf 140753999134952) (lf 1099009161364930670) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10551960982613777399830) (lf 1144001175226966046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 7084369465202851627036) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668572) (lf 9298122895628379537484) (lf 140752589668572) (lf 140752589668572)) (node (lf 3383707) (lf 6125057700878335901710) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 140748494667812) (lf 11074084997)) (node (lf 11745468587) (lf 1144019869408149568) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 8265105202209998159902) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 747682760361295894) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049477) (lf 3416479) (lf 1108015258624950328) (lf 95118293049477)) (node (lf 16308953267) (lf 819742003264143390) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 8264952088618760306734) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936101522781798452) (lf 138001863344196) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 117108525670533) (lf 864780749122306076) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564843) (lf 1144026465202847820) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 8265042165009354391606) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 882780298319167496) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1843357) (lf 1008900880973979692) (lf 1843357) (lf 1843357)) (node (lf 1613893) (lf 8265060165114212745244) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 698136016694919176) (lf 1925351) (lf 1925351)) (node (lf 3211543) (lf 675621311724306452) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764917767) (lf 3342681) (lf 1044925280483475492) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 1135017070347386952) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162635) (lf 6715425585324827770924) (lf 59928820162635) (lf 59928820162635)) (node (lf 16980484301) (lf 1062939682415673380) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731956875) (lf 86871082819614) (lf 1044943972181082182) (lf 9731956875)) (node (lf 134702322573477) (lf 963864887921655852) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653250196) (lf 9298023799943902789678) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298262528114529304756) (lf 1130534361642156102) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429708439) (lf 1008913529384468508) (lf 14429708439) (lf 14429708439)) (node (lf 4094074909) (lf 7379409283991684235292) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 7822338327135587500096) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099197104318) (lf 1044909887320621064) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351717) (lf 864790088797028387) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 7895981169550786134046) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 85221278679048) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 1044916484390191124) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 82469278122006) (lf 548875)) (node (lf 8486322024707295297670) (lf 918834390481076278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 9297969747952281223198) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 882790748511567884) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490069641) (lf 3309929) (lf 1044926379995037734) (lf 13490069641)) (node (lf 61026049810471) (lf 1008923970718318659) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097415308) (lf 9298023798844391161900) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718443) (lf 1130533259983028262) (lf 17114718443) (lf 17114718443))) (node (node (lf 3422724115) (lf 112163273441356) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 1008905282241953844) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 9371954891426951331886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 17181925464) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269899) (lf 918821190502998046) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 7084333436405832597532) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 8265096218100487585864) (lf 17114587295) (lf 17114587295)) (node (lf 3219847) (lf 76971183112204) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3260743) (lf 8707610890496253411364) (lf 1597587)) (node (lf 7046733833) (lf 954868685058244672) (lf 7046733833) (lf 7046733833)) (node (lf 48933703852041) (lf 7896107270340352737310) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908965) (lf 1130531059349127182) (lf 1908965) (lf 1908965))) (node (node (lf 42334217805837) (lf 3309941) (lf 1044943972181000248) (lf 42334217805837)) (node (lf 532525) (lf 819740903752515612) (lf 532525) (lf 532525)) (node (lf 16309199059) (lf 8265105209906579554348) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 129752774836280) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925139) (lf 711654507528044572) (lf 12147925139) (lf 12147925139)) (node (lf 499739) (lf 1135012668878323776) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 9371864822732938641460) (lf 1810587) (lf 1810587)) (node (lf 17181868264) (lf 738665109437841416) (lf 17181868264) (lf 17181868264))) (node (node (lf 14966579351) (lf 819749701120606252) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 9371765730346996776988) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 9372081008709192351820) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 738668409583337486) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 8560172045895129923620) (lf 13221601413)) (node (lf 15772016811) (lf 918844286085726280) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 9371954882630858309662) (lf 1663051) (lf 1663051)) (node (lf 68726792429613) (lf 747687708499165220) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 6346382602072256233604) (lf 3359103) (lf 891820483728162884) (lf 6346382602072256233604)) (node (lf 31339638579221) (lf 954849992085504030) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 7379517380278345973806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662517) (lf 1130533261996294212) (lf 16443662517) (lf 16443662517))) (node (node (lf 30238650327059) (lf 900805692213452828) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466523) (lf 1144030863249358932) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 9371864823832450269238) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513899808129212) (lf 1062924286098341896) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1843345) (lf 1144021519279570988) (lf 1843345) (lf 1843345)) (node (lf 97926681115941660810297348) (lf 9371900838335818137628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 747682759421771784) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 7305649324896429572116) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 1153049058962374692) (lf 11208302727)) (node (lf 130303739076749) (lf 954875282128011340) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 7822230229749414133804) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 1130538757407031332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745239183) (lf 107213927612460) (lf 140750776631366) (lf 11745239183)) (node (lf 1098981675319574676) (lf 810743600102408238) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48934106488855) (lf 7896107279136445759534) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975162455) (lf 140754334302278) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118208171532435) (lf 1144003926019784732) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107741) (lf 8264852999531353325596) (lf 8389107741) (lf 8389107741)) (node (lf 9298167940976408625308) (lf 9371864829330008408128) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304359002305) (lf 1153049057083326472) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125906229502117) (lf 900827139937992756) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 6641611579735509680158) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1130531058946473992) (lf 16443613413) (lf 16443613413)) (node (lf 3375401) (lf 8560181044298291658772) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 882787995705966614) (lf 1138821)) (node (lf 7046750245) (lf 1135007172595253302) (lf 7046750245) (lf 7046750245)) (node (lf 57729796874311) (lf 7822239229252087496734) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 137998105247756) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033271307) (lf 3342701) (lf 1062940778773020710) (lf 5033271307)) (node (lf 96218744414351) (lf 1144031961552699459) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040648847) (lf 8265042159511796252716) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 140748629434406) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 116561319952468) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 900819990696493110) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 8264961099116549947444) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310192311) (lf 1130537662458789992) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020038606860) (lf 963857187447791646) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341871) (lf 7895990175650529263644) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 9298122893429356281928) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293443) (lf 1153029266142167052) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 882795691481956388) (lf 4630585349)) (node (lf 7046897673) (lf 1008911876090232867) (lf 7046897673) (lf 7046897673)) (node (lf 99135754527523827993837576) (lf 7822338308443889827870) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449976939) (lf 747682760227078164) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 3277175) (lf 5906235448) (lf 95118293049483)) (node (lf 7717953587) (lf 954848892573876252) (lf 7717953587) (lf 7717953587)) (node (lf 16309182611) (lf 9371954890327439704108) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 17181139000) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283283) (lf 783715955829489692) (lf 117110136283283) (lf 117110136283283)) (node (lf 417835) (lf 963880281084444744) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 9372080995515052818484) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 1153011673687425032) (lf 2089211) (lf 2089211))) (node (node (lf 10671595665) (lf 900814494413422636) (lf 10671595665) (lf 10671595665)) (node (lf 565315) (lf 7896071240443822080028) (lf 565315) (lf 565315)) (node (lf 876611) (lf 9371954912317672259668) (lf 876611) (lf 876611)) (node (lf 3211535) (lf 9076536752677232869390) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 8560181053094384680996) (lf 7231862348606289805445)) (node (lf 3020251173) (lf 954873085252239432) (lf 3020251173) (lf 3020251173)) (node (lf 1679563) (lf 7084333445201925619756) (lf 1679563) (lf 1679563)) (node (lf 15906726093) (lf 882795697320525860) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 107758045757508) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 1144001176435408926) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 8264961095818015064110) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 108862053679174) (lf 16980549845) (lf 16980549845))) (node (node (lf 10256632915856606773254) (lf 954852741669879836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056347) (lf 1135030261064368224) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 9371954895824997842998) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902529086) (lf 882780299661443080) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 303139) (lf 864786796906020910) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 9371954881531346681884) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 882790748243132424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 1153011674492731412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 91265371144230) (lf 13355835527)) (node (lf 1062944631225090188) (lf 1008918473160097859) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827885064449117683724) (lf 9371756731943835041836) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438324271) (lf 91269867438118) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 96217938911367) (lf 98965710725172) (lf 17180590160) (lf 96217938911367)) (node (lf 1499191) (lf 918829991159496750) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 7822338317239982850094) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798732086116386390070) (lf 138004279394384) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118209782210711) (lf 783713199668355102) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980123837) (lf 6641602571436743295004) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 9371900858127027437632) (lf 6510338079) (lf 6510338079)) (node (lf 17249067233) (lf 6051207673089068548108) (lf 17249067233) (lf 17249067233))) (node (node (lf 1026919682161262724) (lf 963869287243235380) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504384708614) (lf 7527055295275178770462) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 1107960283379187720) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 9076861015148939018260) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 140747555405846) (lf 1138823)) (node (lf 3825524745) (lf 1144021519950659638) (lf 3825524745) (lf 3825524745)) (node (lf 57729259986953) (lf 7527136360068471586846) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1130533258238197772) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 3285391) (lf 9076861025044543668262) (lf 11476770955)) (node (lf 1071961176664260774) (lf 1144037459110920259) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783528078) (lf 7896125292435443646508) (lf 130856783528078) (lf 130856783528078)) (node (lf 17248936169) (lf 108862053597240) (lf 17248936169) (lf 17248936169))) (node (node (lf 29139004465171) (lf 123158389719136) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107986125593821334) (lf 1008906381753581622) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778333) (lf 7896071253637961613364) (lf 778333) (lf 778333)) (node (lf 16577896681) (lf 1130534364192292972) (lf 16577896681) (lf 16577896681))) (node (node (lf 8117414155484147122316) (lf 1134996726899245086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114341567) (lf 6715425576528734748700) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 8265096220299510841420) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3416479) (lf 1062926485121859596) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 1044925280483213348) (lf 4630683653)) (node (lf 3020251147) (lf 1135012667535654947) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147913) (lf 7896161313535881281566) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 1130531059751780372) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787525) (lf 3187075) (lf 127550328864824) (lf 112709673787525)) (node (lf 12282405043) (lf 1144000076923781148) (lf 12282405043) (lf 12282405043)) (node (lf 48933972369429) (lf 7379508373079091216430) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 1130512371275055172) (lf 2007157) (lf 2007157))) (node (node (lf 12147925125) (lf 878300893853155356) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 954875280852942924) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 8265006136212335362102) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347548) (lf 747672310840082440) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1581215) (lf 918828892922937388) (lf 1581215) (lf 1581215)) (node (lf 1614019) (lf 8265042150715703230492) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 9372081014206750490710) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 9076861011850404134926) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543626759) (lf 3178841) (lf 1044925280483409956) (lf 1543626759)) (node (lf 3020201997) (lf 963880284506996808) (lf 3020201997) (lf 3020201997)) (node (lf 1663115) (lf 7895990184446622285868) (lf 1663115) (lf 1663115)) (node (lf 130307900154029) (lf 90168208588836) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603750407) (lf 89620667826204) (lf 1062957271447437380) (lf 25840603750407)) (node (lf 93089501971846011145191444) (lf 864785696119324716) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990909030104334484) (lf 7527136368864564609070) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443416757) (lf 1044943975603830854) (lf 16443416757) (lf 16443416757))) (node (node (lf 12282159251) (lf 963856087936163868) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 6420178592157042720796) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 7896107289032050409536) (lf 16980386013) (lf 16980386013)) (node (lf 141304358953199) (lf 891787498916200456) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1351843) (lf 1135002771930857507) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 6715389548831227346974) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 891787501265010696) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 747678907909849108) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 1107976775717552166) (lf 7305658333200028598407)) (node (lf 1433647) (lf 963886879429279828) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 8264961094718503436332) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958123) (lf 891803996086911014) (lf 1958123) (lf 1958123))) (node (node (lf 6420178585566483398790) (lf 107214598701110) (lf 1108015258624950360) (lf 6420178585566483398790)) (node (lf 65424767508519) (lf 1135002773273673774) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 9371864819434403758126) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 17181925456) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237129) (lf 819744752982736926) (lf 1237129) (lf 1237129)) (node (lf 12684992669) (lf 7527046286976412385308) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 9298167925027583557696) (lf 15101321431) (lf 15101321431)) (node (lf 17249050817) (lf 7305649320498383061004) (lf 17249050817) (lf 17249050817))) (node (node (lf 3154436103) (lf 1135006073083625524) (lf 3154436103) (lf 3154436103)) (node (lf 127008023060679) (lf 9297942726354516951070) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 1130481581190922252) (lf 7449944167) (lf 7449944167)) (node (lf 3424565) (lf 7305649325995941199894) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p33947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24459a8049098a412a433c08b020e04148ac45b38e160c7a273d1fd1e62417c0bf85b289c7138c29484e68b67414c80085b320ba13bc81d84412096019c7c0902905fa219a7c0c5b320a6400482e84ef0882412c316806703c2083417b8867a3da0434262815b0a361f263e6880f10cd16ce80090530b6640a481d82fd0c1e019c1dc905d09de0fd4417889f0f92056c08691ec8b67185c0f0820d2002414c82e84ef0f2e2cdc800861703c2083417b85b28f2f1c2c285478d877e17ac1f483eb026200c412680b501ca45422d9c06707720604083810520ba3f447c08faf09de043401c815b0f8e1f24460889f0f1a20bc8f185b307e90386307806903b20ee404a828723c61e6c3cb878d101e21c446088330fd61edc1fa820102aa038290fc3bf07d5487607187b91059486e29c85330a09486681482192075485e8e483a1069a0a7290ac03f098a04341e7815b103a1f1645f87c4a4270c0437c52118a721412904c3bf009e4822907c457093d483631b8652a41704340ad520989060fa2903c5850a85481630483f2862b1bec2eb431186220c541ac52038f5e480640788ba9103230444085bca3ff078410651fd846240ea8fac05d23ea020a832c72320c947ee3e887dca3f3093c1ac51f7806e23128fac7af101e20cc8d6460d8772183427683f4905320a440e48c5876e178c26183ce87e30ee41f8450d878210f4462450b8a1614c428651f380a6060a300c18100fa188c21e83c1081241847e8817f0b0a13a40249063200240ec300905f0bd60fac8f8c4ad0a111806300810d0d5e0c0437c88bb101e1f340ad805f012203bc7d751ef8d6217d42eb51ed83023f428f5c4c5079d47a68f2815a90330efc40c51e78096066c8db51e585ea20ba3d6c8710f590c8630f807108110c7e18f83450641478e02f809500251ee645a87b885eb227c3e442f185ea0cf417851e1830e1ccc2ba83990eb244440d351df8b0a0fe4282514580fa45128eec1670b1214228edc13d0ace13828ecc58b0d121d828a5c3a92295475e8ea8d2306da31a28eac36306ba0d7c63a47998e0a1e628e9c1df009a07c28e8c45709351fd645287f4814b128424c80a501fd473e2fc81f8a39b13542a151cb813a033a8e4c3a1063120a645f882907e5471e0a482eea38b027407f51c3813a034a8e0c1e1041f188410751bf877e156c2ae83eca37b2364406c339103620328ddc30b11ab2354402c8bd100946e613a827d049203428dbc09d01a146d60c7818901a146ce25786bc9153230445451b183c6092401851af8046175a8d6c60f07e70ee41f951ab877201a41fa48ad913e22b28d4c1e10c3a175a8d3c5810935212e438884aa34b20a445f87a89d6b10c420b8de09c873ad416b8e42a3472324428c8bd10a1231602483ea8fcf075c3f381ea8f3f23143cf91a190ea166a8cfc36107611cfe2a5873e879b0edc1e6519d917e20a28cdc52f0a82121a39fc7310e7d1ace39c86b2a3330edc2ee842307991ace35985428147091c05180fea32f1b943a6519582ce16240d940d98b1e0eac3b340d581aa005c06c51938ac60f4c24351918e6e161c38b8764a31f18d4356518d8dc21b442eb452186da19443a1447b90f221ec40b447788ee148423d518b8a8e145c2cb51898e6a159436b8750a30f0e7c3b344f989f246163d087dea30706142cd84c703291d3e2b4874ea303117439d858b0d1e1d9c1a38646a2ff1cd43a6874f0d6217bc2eb517d80a60f9a3c7c0130f1e1e328bdc7370df61d9429886bca2f316743ad9177919e21ca8bac3a90ed11f062f583e48f330e943b144d78f321f02269c4d309ae150a8b9c59103a545c61638358a2df158c245516d8dbe1caa431c2bf06351e563ca88630a35458e0c491628ed31cdc3b4516b877e077c02a8030a2d317c424083e4a2cf17c424083ec8fd3158c2a14009801200043f447bd91821ef28a1c5f900aa0fa2412c87110491fa609591430a351e763ce87e8814f063c053488d911a459644f8862a2c7150c1a1819ea2c315748a9c457090d1f6e8a987daa2bf19d415147a78fb61e9c8aec8730b39456e310820ca2b3029c018515783c2083a8aac0fd0545454e4688872a2a3116c0534135828e04d4018514f82620504018514d8ac6137a8a5c7370b161a643b3514983c2188c10747b3916a1eca3dfc89f0f7d224e45a8892a287450c3de51478e6a1d3a40fc8c1103d4516311820c90af234442b513f8fa221d242dd11710e91e863d0885a96e744fc61481c516e544fe0df913e8fcf209443887e6a287230443051418ffe22f43e9513f836a2ef23b1c7370ec544f640f88c1111544ee3ff88bd119144e6123829ea26f1e8c4655135815219248975133919e230a153c34d054d44c60f181e506b144be1238278a25b0cfc14f512b8e6a0e04338875090ff1cc443f5129a2360ec2893c8130fa3231c3e8512587860f142a15123823a1afc2705121857e447e123837906b144760c285590329446e88b881290ff15643a048198bea0faa3d2c7a510311e2e3c5887f0b791fde45287f6a23312b42705117918e231288ac811222723443ed511191ae1f8e43d87e2919f2344467510f815209e2886c37904e9442e46788d110211e8e3d187d68b4306142a683610329167e0c385770716069a28fc5a10a3e167a884c45d0931) (ReplayFast.packedGroup 6 0x13bc3018a5907ea20ac41782f522ca14742c9859503023e8c7d4810d0072482c0ac878f05f6146c04b81a9097e1f942924d459f4a01c419088851f6e3e9c18284f1063e3512424c049109248a62f583e9243e489c9144f8589e235121f5c06f07d521264249183093a415c9198f7b9ef602547c2902d0466408a7c2c063235a20b43dc828701c53dee7c28f7904423dea82bd05720720884813923380de3ebe30e8faea45f1e4442384a6a45717c48ba481989b62062424c071009210242df83e9243e118c4428321230605fc10684bb094e21248b2922b245e48c681e9067044240aa917c51b09e222dc822522ba00a08cc7fd522780e2220a8c1d22b00e2008c02491830bd6487c1f48563077e1274308869b091614e432185d70d9a06042705223a44e488c20a922d843240aa915d183110601242f583e9243e48a62b1849d08ae1a6c2455227a072105481e5183841a460c0388886a30708344438885230622dc10e903ea44b116c0534e5b9cb2396c2a15029a0520f32911d027043240e245ec8bd2071488681b846f1ef5413e2168421209d486623184a6a3df117c24f51978c3610228c1d02b085a40b2825c259059e1fca800c46f2331234639786b10e59231e2988539093523061d0831a917f117c01848bd8466415a443c88720aa105c83348b78466086481648b58c3a082a452c8a520aa103482648a588421054824487b8a4e21ea44fc58123a122263df8012910f10b420a9056910b188c20448838c2a102243dc52b093521e62a6918290e34494800486f877e47ba290c7310a4121b639a9196832b06140ca41a3830e068a0d4c18703511d16398874483d7075c0f54197830a065a0ccc1850331064e0c2819287970edc1e543d1876e0f420d3c187034d06960c381a48403076410043f587720fd23abc7330ead1d76399875c8eb31ccc3ac47558e661d523a0c7310e810fde1dc83f68e871cc43a1475b8e661d6a40dc42720951f9640d87e48fb3206c3ec480b90f6202a407c87b10f11e6e407879a8f77203c3dd47af901e1eba3fcc8710ff121964388864906321c441847cb90e21f2a420c8a5108120de45288368fff22f43ff4809918e20223f9c8c70fe520e646888389003234440047f1913e1fc2435c89f116d115645a8454848b22d41224847916a211a15ec8c105791e4e46087928ff722fc3fd4789917e1e222dec8890b7921a644385bc907b22142de483b910616f2292c86f0a4920e64348524901721b4292480990d6149222ac83b08a91fee41c84548ff320f422a433990160ce23f9c80906710af63fc82bc8fe31fec15e42458fe609123c9c7f10489004e3c980128f231e4400947898f12004a3cdc79b00254816031920486430f0419051cf83be473a8d9c7392365476639b91d8a35b01a48d65195831646523a7c7350e9d45f61df917ca30f1cdc8c35169877e45a28b3c3bf22cd1f061df87c08237063408d46bd8e721af2129c1e304a51d8639b87608ecb1cdc3b247678e6e1d9a105c1e1041508260f08208833f06240cf41f983be07e20fbc1df03ed07ce0ef81f283eb077c0fa420783c2081a1f3c3bf07cd0fb61df83ec8c8f1cec323474d8e6a1d323a5c7350e951d2639a874888130f0420442cb83ca0b2a25cc3c5097107c60ef81f08367062c0d947518e6a1d4243fc36f10fd0fa61df83e887cb0efc1f2431780f20c5a433c58b10cd1e3630f878ca3230e948c840d98e6e03628a4c07d2291450e1df9142a25715a48955209869a0d1c18d427d8062172c105427784ee0cfc13e52018a56127a8fec68d0d4d40ee06e8156841b40ec119820ca09700fc82551eb8092110a8e6c5f1241144861d091208faf1f5c19c887b10151fb640787eca2f3116c245517588ae122a8adc63f221141962c39174a0c71be43e6d2010f990c5e0f0831722b541863c7882a8f931f240ad505f8b1a417622b8498a0a721d4427c8c7109d412e1db85dd23d539761dc8e5ca0031acc2a181190971136626c91cc879f0edc1e7420f80f2078418b820e9fa303d40184faf83c21a341054e5d89de0fd2433c69922e91f0e24a85428f1b0f0403d85030811083681d820d1f5d18062b184e0801b003407144e7a3b6074a106d03b20be1e3430a83c109ce102c0f0807d0812219c105820d0e16418c72e90610d5e06047e882db0c023f44830905d209647f4458816d101e40043e191e29e6315d48bc4e5da0ca417a3c6d03b1cba3cc43c6806f1f5d397682984e7083a4172448c8c111211e36829905f20761e3430b8fae8f1b139c82e840f2096417c205841d1e6240ec72e83eb1f5d128622b854287d70efc2f5804907d60fa42b181e104160834048878d0942486439484e10d4214e4258848b016a00c290cc7230d9a175c34086570d5112860f085630e3e1bfc27085d70a72041c32b848a893b127429984a0a3fb178c26486c88f6b22fc3da489b916a226a8f6c2630bc211cc90651518126038a403c8d1100e0ce2273d15109cd478e08684c5007e04aa8acc5810b4d4546433806f2431451640787cca05316a41f94867a07608c479844e7a3fa3cc482f84e70c2a0f0421f840910ce40ec0b68f811f5f08648144f8183c24512433c615087e060490c83c108123f4482e85851cba0784105914507421c2c18e8509069a0b1429c84ad10ce)) (q (ReplayFast.packedGroup 6 0x11c2f681f7108e021c87881df01c2041c01d4fa1808e01bc800403b80c60de47d08279012a0d341258fcb220e184401d90e3077e487c2eb86df2365211e04390f1200a41c402380e121fe04140838fbf21f63e840318415108e44147dbc5ed03e9211e30183f3007620b487188472432450a043cfb701c2021c8029071008e3c947918443200240aa801c1051f7d3ede22090029f4b12b490342978ac645d2070c17f01c23e84021829721e201c47db8fa5220922de0218090852f0a5c0708fa1008643fc1f7850b116e40a452c909e916f40b488288b72043087484f48b7a05a102c81084ef1f7e1a9c34288b6a05b102c81084ef07de3efc24e86112052427c45bc06f07de1274105818104fe22da14bc2972057427c814c219218d0a5e03580e11f42010c04e81e1052e43c41e086231f0200c410583a110570b1418e429780d6056488380e11f42010c048840b013a408487f8f251e46019c277860907ea20ac40f9029220a1104800861721c641c410585e500820f3414b846301a646dc1bf8274a05318943534ff789de10541fa40e181c23efc7fb806b0122011c8389005844a431a7fbc0e11f7e01ac7fb90f1087e4414353821d02b2427a7fbd0ff20420fbc277850b1fee400e7db91049fef02a422090e321f612242378b409f6f08cc86340e19f6e40840c08ff7021a00e48638089011a102c7928f23044a41c41199105087e400487880e1213d400630b85ed1fff47fc10581f7224207d27fdc5f903ed3fe61a382789f6f431c1129071008e02440378219213d3ed62fc81f49cbb397427787958f2a20ba7d9c10d012a00e41dc90611cb93ec602381f09f5b16149074fa980e23e9621f8090891f200c1854489891214ac2474fa38c4603bc10548b58cd61a9a17dd15308ae149c24c429b853618748ab4159853622d20abc10d02ad01860ac82fb00c23eb421f8fb304663ea2030c2fb00c205642058fb11ff23ed4304817f1f4a019c2778e5d105e0bd403781811f463ea490582f7060247fc3108fb69ff33ec41dc806f081618748ff82f7030205fc7d18fa500ce13bc90582f5105e39742d48603242a3ecc2208faa9cbb019c72e4fd78d96175a45ec8730b350bee0ac8061117a01bc30b820b087e0bea45bc06307e2246c41688c70f72454445b4fd587360ed201dc03b08de3f3a7e9c59b101221d27e7c4a7108a210c40f919d20513f2e03192050516487245ecfcf20ce22f40ac806300c23f2c30e806f081606040bf91ff1faa401417b84ef110e0fc27e5cfcb11793f3e45e83ef02b2110c7e588bd00c2187403181590816180c1f9882d0f7201241df83ef00de06040bf820b04fe038c04988c7116d3f2e1f7849c9f870afc1754d858c42082a45ec8bd00c23e04037862304160e841e08d849f4f093c2eb4d8580c201bc105806100de06040f08159011a05fc34682a3069a0934018811b0fdb14c429c849e8c8b14dc2a0849a8b2b136c1f642538b1a06ca04fc645013e094a030c0611f4e08647d4406182b2023c0bf8181114a10fc22085951b0a01847e4902b204a13142778fce80c30564205817f0b2a36141dc8181114a110430791ad1fa620ac417883305ea45943f6806109de3f0c10c8fca8b2b05640bf88a5087e023c81390391ffe415417e905b0e4216527e9c219206d018603081d902fe060481e90031fa60bf4086803f040240ec3c74fcf969221ec46384de897f12fc2534fc3898a146a7c2c4570909165618f859516393e0e8b2882e9eff21ec8ac4f7b8bb6189a7bbc8390f9d3dce2ad84de9c531a343544137826e046a713c03b20010f3e2f183ce8f6f1edc0714d878b1a0e8c0d94305860a038a6a2c049149b17ac1f442fb8d1a12720acca4d05f60564021817f1a8a3e947d88fad09de019c0c081071f4629647d48fa705fa183c90591e507e9351652682fb02b2010c0bf810714b2361c6c28d45245a40f26c3d0391ffe409c17e8287162e485c57a4d859ff608647fc4d4589de2cda443c82f05ea482a1f5c49f08ae028605080d085f7083417d81590086083452688870bd60fac1f44a5980de02421f5c20d110e12748e886110a6e0fac9114a4d82b2041c0218071012122de0f0861d23fe00c4162811a914b22dc81f821d20450c163dc879082b305640bf820d05f60c147b98fab1f4a3ec42378d451f5a13bc6c381811f4613146c688498ac620a626f8539090d0c160c08305244e08340ac82fb02fe127443d88c709be454c4149055209a3e0c8018fd30772018c01d809508de0434526922e90530604913884900be20a42778d8724422cdc27783f1105e0bd40c081cd1abe0ca4905869f1fad20a68248f7f10523f3a424cf771ffa3f0c414c46f098a3612182c20d02fe056417d83051092017c24e88a520aa41348338f83007640043018828914b0bec424905709de2cdc0428faf1ef521267bb90051ffe3ff43018063007620a4800459589de13c482c44bf908e2082182c20d02b20bec0bf8071064222140c0831f097e48c402f859520da40b41828f848b2b212481b8fcb208a408c1db85dd060a1652424c221204a3f2481983b70bba0c042cac4f1242912fe8028ffb04423fe217dc8a500e2220c827904d0846419a0acc17f10923dcc8c18049041a3ec40ac92291f6505667d28e271c5235147d683b900ce) (ReplayFast.packedGroup 6 0x11cc3cec0ef15c507ae1a983491c120a8c08289bf009237d40f58e83044a3a6a0f5c353137e011c436852f0a820124246804500660d0413c81eb1c0a11cc57141eb844a07ac2398e0c83d7178431b818916fe194c44a8897104a1e741e881eb024e38e26facdf5044a3aca6facdf5008e39aa741ce8300aa01246e54e839bae011c72b4e099d06382474891eca59315dc94b51ed9b964b1411a820b0c2e398a748ce091d064b1411382290416185c6f54e099d063a447028229042238648f68e089d2314bc2a089bf009212341a0835304f23a0c748886d00924b2472b847318b60a249658e4ea593012411482111e2611cc76491ed1cf53c4e0458ae29d2339ac11482111d213a0e4df80471d0637d410d82351d233a4478991ed8c2e082a741c52f0a82063c0c6916b091a26fc023803306820d4c13c8e831b8a086c704820b0c2e08d470c4e8384c64b2423985e123da316c44a8289104a0f349658dcf084a3a0a965c20b0c2e1a9a964cdd7043639ec1058617046a3b2213ec1e104f94b061e084a290db4b044368e1ca583097c1318e66a57f06340c792c8937f4b041a0835304f24afc2a0852f091626fc7048211043a38147db8e18937f06340c78263137e4b1c238916b1d06084410652c983ea077c2e1803093830e2c1d849bf831a063c4df89c100614b1e963847108da383a963ce1308e63b02962d2c50422089c6e752c59c9e086c6e552c3a58608a410e8e4ea587398c1088e88a5830d041a98279257e06340c78e8d258200c40ef82111ccd4b061a0835304f238742a0852f077e123476692c32582399a961c5c303e94afe2a0818d0a5e063c0f08031077e170c24692bf1c3a4b0c0fa8e66a5870efc76692c184be27042378ef8a57f14bc2a083bf091a4afc2978541077e123413089c12582383c2368e12a5830efc96052bf8b860efc95f826313824b0623984711d814afe0fa8e0490db098470247958aca0df4436460d89da1e5430652bd815e065a95dc14303054ae632b86630bad4ade2f885ef09b94ad62a591290e8549663bd9258a567162438581770a114ac63bd83830ada4a2c8a386cb254920564028814a55f1cec321c6430a854ab61eb844ca55705bc0ba8030a55315d439981850a9a2022953c24d05454a9633086550bad4a8e36986e30bad44fe89f859aa54344fc2ce529f8c560ffc221529d8bea206490f929b8192067a94cc5390a66142294bc1a9252b1f6c2cd5293919e444c1cc9267035219d406d84a2a52312b42c283f923be141c947c6e9029a4782946c5750aee30a2945c3830e994a262b69258a50f04ec17842a58e06161c3b242a1854a0d1c15052858b0a0584284528381de1a3415152818ee21c0c8ec48678e06219a93fc077081149f63338484a4f71ddc93ac68b24e949e609e84dea4ef1e94292527587521d9a939c5f703e908263108208a4e312d408d526f86ee451a936c5290a1149ae03a8206a4d33e0424e524fa49e2322933c3990afa1d6a932c45f014d479608e91e4a4c70dac83886c30fb2233492d526184ae0b7a8afc0db22bd07ce2f981f2a4bf07cc92ec5f70be61d4292dc6510aaa1d1292cc383228d14862aa8520a20f1b0c88352578ee21a2c3cc52558d1a03bc24f52538efa494636c874ca49f2144267524d88be039c053524b84064722924c6650cb2175a923c6bf10fd49161c68758a4870da43618740a43b0e0490e523d817a48f2920c24701de48fe34c83a9054548f60598030a4770afc177446588ca132a91cc5f1243d48de40588caa46b1ba40a6831ea467138429c848aa45f050c270510786d2441c3a0522d900a1f7a90ec55f243948a62fa83e8a44f18741045223919e1d6a910c4b1023521563ec8854a43b1e048d6521984f209cc2f981f6a42f0dbc2ac86490e85485609d82eea40f12b428348d583fa1d6446a8308a40b100c2eb51e58d7e0bba8dec075006146b633491468b2f232c4078596a34b19ac0628278a1f71ccc37982b321f5460e1cb839917e9455e1cc875922a344440d4513b8152192413c5107a2760b8a882c34d04e943fe40588d6a0db02bc83650fba37a1d72878c39d0545438e3798758a18f0acc403509f85a6099a836c3c920e241b423b507186ca153c0578199824e0662836c8410fa9419e2fb81f2a0c305347c3c6e906393cb605786511e5a3e1c1158f90a0b317b40f950578bda413e02381f4a09310fc913411382260b2a14dc07505350f3e26483ce82b301d40ac50458f5e020a81ec04d03e940b62fc902ca0771ad416550378bf201547ff42e980a217dc17481f6a06717e402a83eca05b015490f481980a62062815c5eb20051f0e24887c2a053050c177445988b2191a810c2bf0639401604a829301c5400e21d83e8a003188c105405d8c12017401a8f71a0020fca01dd0c7007608c47b85001a34a020a7e5c7b101613efe2fb81f69e470afc1d0831c908f149c284403b807601c44238f229e4b0de48974f238d4e186c88291fd04164082423d00520e23c947918fa1205503860628488810f058408d403b8076041c070403b908e40148388047007607dc1bc8086807700ec80290710bee1caa043c847225e09e401d9105200a41c40239021068e0d34037820704160c742e5815f236100ee87890ff0076105487d403b81c2400c87d900520e2))) (q (q (ReplayFast.packedGroup 6 0x16411a8e6a80b31a6c7048447069e21b402c82311d6501661a78e09088e21b44df889500fa20946fa8058904b08c474f40598c120d3c704844710da209401a89bf00b23dc2223c04d088d38261a78e52801b00340ad4d8d8e2e0c8a223c5f304de07d21a7c17f030238247098d8d069e110421f8e0d00de38c40378189031e26fc22391b49c1b14dc29e85071c3a086429e852f09be06340c78e371d0a39fc7068e7a869f384c6c6853706920d3c29e8e2d14b2024418c806b00e2141c70e82191d0a39fc2778e2b0bce0d4c1a08349069e0a741128e4f03ee0bbc35f8b1d15f60c041458ede9c3b08647234d8d9c3a363452c806f1c63041c4df4d8d9cee3634716c107010a26fa70ecea71c7239240c685370a5e14f40c78441087e137c74d85071d3e383626284ef150629fc04480309b1b392403281d91d4e38e429b853d012201ac0388e2d0a0e3a7c277860f1b1a47347518e0d082a3eca6c6cea71c7214bc29e84df1d3613142078d8c9c133824709c015008626fa704ce131d56382410c8e889c273824119821d1ced38260c6818f03c201bc9618031137e0f040838df188860242223c66b019d07ae77c8df103d638742238353068209d40838dc69be337c422382271ccd373e0c6818f03c201f40184dc78a820624297818f01aa033c0278484888f07ac70e8541031a14bc0c781df009a371c7468e091b9e45ac0188ecd090a0f048da8ee3088e04046f8803723e9111e0f58e1d031e01342a0818d1b9e077c01883c1088d373e70985410a6e126c0358dce9c33036c24d4e1380e2373e6f88dc71b9d38267048e131be1382670480711dc610547824e0983d6387402681df031a063c8b5803107823b342068ee29b8f150429b8dc700ea38626e3c1eb1c3a01340ef8541031a14dc0c780310782126c0f58e1d031e01342978541031a45ac2428103236907ae05481eb1c62395c7048dc71be1395e7468075137d38260f58e31015238220f5ce571be2036c2a080a90a6e126c03881ea9caf036c2a080a90a6e373c4df8e1980fa126a709c42f1e09383e2be81a89c1301ac0f54e058c4e44f47134df98ab20dbc3a14ddda22a0ec26e9c07d2001373e7468dc7843e3aba436c9bf002a0d4c1a0886d1b8e01d46e78dd304f238126e9cdf91b9f26fc4368dc700ea373c10e8dea90db26fc4368ddd00fa374a444c889025538167db92c490db0fbc4364dd78e0614126e4c04704e526fe6e48faf22ae375c6e481e1031a063c4df8ef51c120f040188047045208324dfcdd71b9207842a0818d0a6e063c4df80471c2526fe6eb8dc922ae383c2a0852f03c24b0c243835306820d241398e0920020a8c7028e1901de26fa70ccec90452395a709c0311c230f0424c4e0f84aa38447078e129c23011c95f4e0f83c24b0c7078e110846386412f8e629c2307849618e0f031a063c7948e11078200c40198e0504be11bc73184bf2331381670282291c31455e2a08dd71b9214dc30b91ff22ae1262709ce1304be0832707d2c71c1d455e1a4834f2092396e0b6870b063937266eb83530692063c0c591571cb60a7c6e44e5ba2ae063c0c5905922ae04146eb4e118a8214dc297853d1c22097c72d52c3831a063c1df80490061455e8ab81eb0a8214dc961869b093d4b363b5874ca5971a3414f52c784be395a8abcdd70a82063429b818f03be011c01883c10936375c0c7818d03be011c01883c10a8214dc0c5810522ad47b61a98349031e062c07f8497053d455e07f868d0931416634680fe9e530fbc7044f2781de042276fc69b1e4e1c7c7944dd79bae3b7c7358dea9e271b2c35e4edf83d63b7c35082311d6d3b7e6fc81ea9d2315f48ab4e539ca637e2741c78d030537e63508df89ba7373c10c8dd29cd708c47554e53844e08c47294e599236144448b4e098a8214dc24c4e01892e04226e5c2291b95375e11a82331ba5372608280fe9b8b171c33949bf88de2b8a436c0db0c89111e29b849a83d707ac4df84471be2011c73382251d5d111e0f582311d5d07ae4df834106a609e422381eb0a5e01242a0848d10da012413192c71e2507ae1a0835304f226fc0f5844710da379c131834106a609e42a0852f0916378c2388ae3021238046e483c71b8a11326e4c18916fe0d041a78e831bae079c0298dc907b6327409382eb18d938066498497082a37726e2c69f1bf121b62a0852f1b8a01240238045091a21b49638e011c1e14bc29e8e1509be131464e4897897e0f32223c447104b08c47064447904a39ac70485410a5e122c4128263010207ac4df834106a609e45718109112e098c0408e911926396424b84469d2310c424b8ede9cb3015424b82271cb138262a0852f09162094131808106820d4c13c83ef1cd6382420c844b192539ae2388e09846a3bd2412c227104937d66fa8ed7085e3b6a6fac419083a3bc244bc4971dad209641288958462086c73b482583d6184413189bf06820d4c13c820b112a1a04412489582b202041a0835304f21504297848b021208342388ae2904b00741a0834f00a217b482c91a90f3b1b3c17741eb83d608c4706852f0a8226fc1a983491c1207ac1138231104a1234151834104f24b1c131879c904b015472941eb937e07ac41283c71d0608946e9482583d63714131834106a609e41a48e0905461504297848d1bae) (ReplayFast.packedGroup 6 0x1d029d2c4c321554e8e1239154a3eb19948fa5155874e45529d0c0c704e54e7e1a682eaa73b1a24993539b874a4ca29ccc55508e21d0a066c0cd0ad645d27b7c8c70a0d081e1049149040e01e42854f379e6e085c7b7539787564e563b89328a7130afc99c91210e724e22919c56324654d7e9af8d54a7270d8c3a0537d8db24df2291c5230eb14df609d837d26f94e461be877b26c545563469154a71f1ba4794538d829a479a9aec67526b94e2e0bd8ec8a63b4c743ab5389857e44841d0873b24b14e1e2c28884a70b1b7c9c1c14305e14e0630c871aa6ff1ba433a875ca6fb15b4943819f04de1d429bac77b26e94dee31a844aa6f31b649bbc77b22094dd63348e76890319ac13b40d981b219f4240537387f6111297dd2fb0a0d4dc61fc8444a6df06d4626536da24a45fa9b5cdc70c420a7a9b4c6e923b14ca63449328a6cf1db48a553658b16483a9b1c6670e9d4d8633e868325454d7e0fe8d0ca6bb036c907535b809e137a9acc17903054d5e96b88d8a6ab0fe424e53538d9e46d29a8c16b0802142a755c345069a3aaa9a7c14d06314d3688881a6a0c33ca483081a6a69316343469348a69714a429c848c82bb050c160815ca69303f4907534785d602dc063934583ca4bf29a1c24707521a2c7168dc70c4244e299ac38d2669457e933915f1c1d4d060b38ec8a67f11cc852513ba22e1f441bc85591e0a395c3a1834d22754cf609d8714a6771cec1258358a6730de40f786dd05d94cde33a86a6a66b230c46693339d9a4b5a998c6350e554cbe03580908e2b033438a532d8dba18bc397532b83de1b7417853298b161d9a993c7710f314c96324874482bb0574910530b81f24c2a991c6bf264312b48ed531f8ab21d0a98ec337051e0c227e8c0fb1fa14c6e0c682c1223d4c5e2ac836f262e065207bc6330dba1caa078c0f701e14c660f6813f05e14a6e0a2929aa62f44dc43f531580f2082a099c133028a00c2989c7050e59445688a81a2a623059476452e18ac64b82939c37b236a04ec0cf82eb019249ca987cfb509c54c360a68182a61703cc0185309869a0cfc1a98fa681e303c401852c187864b02983cdc7069a0cfc981530585861af2981c2ed05de01440fa530185861b3c8bd50658e06419297fc45d0c8d4bf61608030a56b158c1e992b509b91c562b5819e8e1f1c5438752fb8a7212626e3c29f25e60a8a2a0c52f0a82371c24552f9809e11327d3d1311f4e0d6297bc38b070e306297ac04d23954bce03a91fea5e318d43b886aaa5df0b0c1ac52ed877e0f04221484b90962282975c15503450bce16182f284f709ec17952e986b244c412585d69c230f0c70852e783de09da972c04f07d94b8e35b85d6a5c30f4c242458f8b1e0eac3b452df8d2a175a387c70f0bad4b763b8914aa5b7092c22c52d9870e44a296bc7a507614b5643f92d3823a1afc27152d18af606a2967c37f019a09e2963c3a306b14afe0aa857b034d4af61e9929ca56b14e4242529d8286138a945c6ff0d0d4a1615f81650639496e1e984e2a4b3175c9218205063509ee1a6827aa4871bfc38485d6a45719fc34285d6a42b04ec1bd819ea3ef161424f51f586f207bc8f6c24704e9479e1fc850a8d0f1a0434385d69e631ccc79851e58b023a8a74fc39d1d3d473e1b192b4a0031b7c8004ed78bea3b5a75ec5671d793abe22b8eae9c27373c70951c7896a4a128dec4ad24f146d61bd921480bb106402e4ff780ce3fda7d1c07d1f451fc60ee87f0857b077415e424583b609123c9c1db0f2511561dd84548ff30eec3fc47fb87761fea801c36b20053ca62be8f289df30e4c77c51af8b02483a8ccc5811d4d39de1be8e769caf0dbc72b4e538b16394a8bbc55d22e9455e2b69258a27b154492143cf885247da01fc03f079d44b61b6925a9d93163476445958bea16526e7c3c11b9d3ed602a8fb4a20b15b49454d4588823512442c07d1109438e02a91cea06f0e6488988cf0afa3ca40d386e9029a1422801c5572579051e0a3819ea0030afc8e34fb38afa230c88988cf1f5f06a47b8c28b24cd3ca61cc87589e0b0dbc2ac87d1222e06548f2887e9df315e48714ee38dfe1c2495c4edf8b060e943b24ed787ca15ac94e4ecd8afa444c46781a706021d62764c3a701fa06ca760c5750b353af60a48eb38dbe1382757d22b090d3aae1608e669c2f15cc2a6859a9c2b385c70a85429b0f05dc6c34ea78aba169a27cc4f9034d3a8e24f852b0b4d222604a803911113a7e89683b49d37166c746d1770eb13a262c783ab0ec93a1629385311cff1b7c9174e7b82ca0e8c18c4e778db21d2a735c68901b1399e14f82a3013a46f2731c379220a0bb272bc559032d394e34987010ec1392633582789c8f065c3ec88cd0e8538e638187289c6338c424f46718ce21d3a71bc68f0bad1e9e3d381a89c63471403b84989c5b0ea43458762862b1c0418a44818756163c06c87650d060c5223ec47d0902150a715c10323cd165602985949c3b18848ff443fa092161421f85eb0a1a35142b184ad0941384e2f5843b200601f490f88831c1b158c22b8fa49c1301bc31090369beb1b5c3a64dcb80e605e244ac8951db63b5c2108ebc912b225476284151d812256207840d1de121b633580d0904b01dc8f6434f804a46ba0f5c1eb00b3209402c834f10da37ac2238dca904b)) (q (ReplayFast.packedGroup 6 0x5ec0cf41478ace0dfc0638146a86b0e4ca1a547f874251faa72d06703e61d2aa71c37707364fc2a70c2b305c5537e1bb8df4a9bb161481b531d89e2069a291c8cf0e66148c98e54db880a01faa6cc3630e85535e37e84b30a09535637e870724910a061408306a9a714ec08d54d1847a0d943f952cf8cd64b3a3a2c3690e8919c61c08670902b0acc1c3946b102a0c22a67c3810d961d32a66c38106b151cea39911c85c70d9c171946ea98700a401180fe8ed30e942c594c30d1e1da2a65c70323e153260b2831ea98f0dcc1da54c58c9209da863c38f218d1f5e1c782b30fad530e2c585d70e1e1a4c3b447178e2e47c235dc6bb096a0b2aa60c32528d552fe3348fbf0e9551f61ce837328f90b8615982e0a403149c900543d871a50f225bc4b70d7952f6a56875aa2bf444c467915ea86b15e4a1a54bb8c921afc3a254b98cea4f7aa5bc3f90895524e88e887f023a524aa5ac3251aa952ce43f86e928ed52c6a379137227952be0b28252a95b0dbc46988d925af519496b54ab8e161cb26fac5651be90b8e09382e2a953010c06854a791861f3c1b3911d05aa21faa52c25d100d528e18a866d8ad219b2a50c0430305527e2bd8dbc9faf1b5c394466d8cda1b543a4474f8ad21d3c3a6865b0cda3f5aa4ec6150bad526e2b4866722e9526636b872ea92f1b5c3a454958eda39aaa49c6bf22313a263b88e88a8cb0dbca32541581525052930c7cf0fa6201c3ff9260a9230e4c37991bb1df11e6e08f81230f35523e184875d03f619d474f548d8be65202a45c20305390c3e187829ca91309d402694878bda07daa42c2c729071b348d95481808e07daa3fd113119e41841a6915ea8fb091c89a88d30fba457aa3dc70b02da16cc6e9850aa8f3453429c9192a8ef1afc394463b82da16148f842458c760912a3ad11d208e51ce16e887ea8e31b6c397546f86ce154c0938194a20f15640939106a8db204ca35c387076144d61b785590fa2445c89a515f8732457a95fc391257d44d672b91350e8501e61d38078a8d31f440ca4fd985ba3f627fdc0551ff5519e3e987ff05bd51963e89117223a48b616d887e861705542bd830b245a069aa31c1e9208d5186a308d17065634faa30c327065234828a0c39d07690b8e8a082e2a8bf1b6c2eb545d864e42029eac55906de4f5472b4fbf84f209d40268fbea8b700a400d80d0a8b32294a2c8229044e3d32a2cc2251149515e1e283bf09b95156026804b05d5505ea0b8810a5bf1a4496f4eab8d0e3aaa81ec2bf2079514e36c940ea8a3066c22382f0a07b066c81e544fa83a1d2aa26c02b003a033a766c3931d9a1f3aa25c57d0732069a707c3991d9913961cc8e0e891b158c246853909c951262c29124a88f1a34907469988ae1a6424f54458dd24cc2a21c5ed0bd20bc2a20c3f91edf16147b7543f8cea036c1505269a4d20a828a6c3d322994ffe31493fea87b4d5c3ad52738ad649caa1dc1e303c20a7aa16cfd1285950e622e8fa4a2a3499c1cc857d22a150de175887103e950d6379875ca8670afc36e86cf24b147e639d91f8a86350a48e5542f895a158c1e984dca7cf233c9f387330722061c88988cf1c1e50ac06d880704760a8a03cc0fd1d92509c03c829ca85b0a849538203006150ae1c9857d1e520c0c0d352ef8e724bbaa14c04b009a0bc2a13c2a3053a18748ff52cd86fa1b6496654258db21dac882529b8ad60dec94d5423896a150a902c49f093a117490241498dbe159c0a4503d90e240f417550618afa0e6488988cf20c121c617585f705dd143e374850e835f06bc43852c7857e4b1a0a4c149223150863f18338a83f09743f9541d85da17cc981541b8c6a1a8aa0cc5690cce1d42a0bc8cf1e5150563248296a63b0e3c4678801263a201aa09c04f23955046382831ca81f18d4397540da38a00548e5511ba23621faa05c5630909502636e86cf2455501e6e9849ca80b163490754038f46235a9d5c39f27554f563ec93d48ef30e7c3bc9328a3db19a48f65401896a141a9ffc6210e4d4ff689383b0a7f712ac27cc57b09f14fe68e28015236d4fde035806f05394fd62c69124a49705a492542e7869a0b9c13a53a186f207b49d053f3873a4fc63c183b4a7df1dbc1da53ed8b161d9c3b2868f0e1d1b8e1bc86e30cde1d2a70ec50b00de38729f5c231046a086c83c4f3b84323cea9f4c6350d554f9e33a9266a7cb0dbc88e53e387f612729f0c6290e594f7e33586a8a7bb12cc37e86cf26094f6e9248791a5fe175a122c2450f214cf61bc933ca69b0e642be934d24cd44461cc9110a7b3125c28553d7857e0c629dac0a92769391e1b785591c8d4f56466874490db21b413953d3a616094a9e8cdd5046637ba9e7c69f09394f3605191c504f14f2e1fc93c98b0a12629e3c34d04e53cde79b8f44a5f7161497d53c586b214fc05353c38c4201d410553c18cea12729dfc06b0122005c07f53bd8972150a9ddc081030538de2c58e531c6e1d9a9dcc57b07323be40aa934ca76f1afc39541b3823a060a0b1c58d261606cc24f8163117d4ed63d18e56a7670afc382831aa753031c9d4513b86de44ea9d8c39d22731e1c1da5111848e0a7489c80db0cea444470753af80de36129d6c06f23fd4eae3bc83b4a7530de40cd80b725fa0baa186d22d0619444688892669d131c1474453a7898e) (q (ReplayFast.packedGroup 6 0x1a7c5e25307872e3cc281ec1df20794b1e2b68750a3eb1a343c3950a978b05649f54bc191d60aa447841f5871a3cc2017c02f03ea16443c38bc50f0e2f0401751db8a6a14fc24c4bc581f603d45e24dcb86764c0a5e2c6df03a6050c8ed928709c612c48b54bc183ea164436f81d325760dec80093211b951c567da84868857152c2a68abc8533152c2a68bc084d71614708426986de323a0fad55f005d012e06881ed009504de2588136836315342a48ab482f310ac86b414583164b1a07fc90f094a242202bd3d1046208d4756402f83ea0a641bc87870b2205140e9813b0e2a4cac1f28189005e015c175952703060d141a68351057e0b041398179033a5124134402f8f0e16440a281d30276062414c81b1005600940178e1101fe14d42c2912126b106c614c81df06f21e1c2c8814503a604ec0fa932b03621a9c32c8447033e1254ac693ea83630de431487230d420bbca938345058647d49e64145853205142c68e11260e22d20a2c1ab0362163414c83791c224c1c35381b5028a2f140f1945b04e505162c68e1101f203cc0c581df03da09ac9859579268a534a02bc145018e015a983c7230d42398c0ef8bc485cf0de40f6931905ce0baa97ac361032d40f60f1827485331e1c0fa829908ae4bd435093070b22074c09d837b0ad6067c04e9527238a04ec1bd856b033e4a6c939903d068a0d349a285cb1b8d4c1e22b858d036a384424c8591178a077cab952f58d4e4bd43178723250e0bc4a18813f2a790a660fa93070ef6554c35087870b22074ca8580fb02760dec32481eb1b8a060cac486cf0dba19cc39d85d127d647fc14c82bf1f4d56261bd95890e56067c3c68494aaa7174cabc9542a98717cc33953078f0e1a9c314862f0e461644aa981d3236a0d141a682bf05864bfc98394c2a5eb40b4ab792f50911563e8168488ab1b0f04311888527ba175aac5cb47094a2cf2ac4d4292385561e24a819eab0b18a431787230d424c0c0f2834d0f21021e25a8086ab072aa4ac0c2ab155555fe571957d894a2b82abdd02d05e155e62c68e112a8145f68a183e522fa17d41785577aaee08c41198f6aaaef3d2c11a90be9e9b08cc7a655758bd217b4176552baa6e2c9a9cfc21b046a42527e1c6a1090a17ac90f4e9b8a96151c6ba4bc5aa82550a2e7caed16020aac598427b8a9a15242a38bc483eb07d49bd405580aa09ea173c37905cd012e13a804b273d1256293952a892315d474d41f5892a12442c88fc30f0e18d422686a70be219240f585cf07da22d40fa957383a603f4a2ccdd328b14fae9f58f4d043a08cc79c4f4da7d63d0410c8f4ca77b15a424245cf87f2006431a877b089a4ab42f8856f277a0d0c1bc85cf0a854ef63bd8635277955c6330866707d94ef600c92ad00a601542b782eb06a20b0c9de4fc387f204ec1bd80770c6a1a9c7e1844d0be2459c1f68483033d3f0e0da813b06f60064226818300aa3f0c0bc413386f64d1417782ed03be04caab7c56b090955b6aa889c0841f083c282556b87d2006c2eb556991e20aac475552397c2400c5b25517817e00c209bc2c1026d174e2e285d30ce5413e2f9904e810f0b040434dc58b7e3712425c84b094d4a56a8b95230aee4a540d24bc98a9615342a48bc8aacf2b041578ac8aacb152c2a48b44aac7005c00a80feaac32c941568af4a5d30de4974555f8286550a5e6c54b0a9a151c5e6533fa67e42e2aaec7d120054bf687290f3083e3d92908d211093109ae1bc826b03da4bf2aadc5f107c94b962f892e48b9f19cc2e784b8aab354a4aabd5152a45555609f8056aaa703f4a85555186c20d7c1b18b86aa9f0554aa5554d80e2011c04847db8fb6069aaa5c577252a069aaa4cacd015e2a9aaa3c047265d55162b9859aaa8706ac0c15541827e04bc985427b86f2013c029827aaa435484564553f83de17a4731553da43e1222a9cc2c12a7154ee27e87c2aa7304bc08d53d782ce141a8fac24723ea50ec9ed407580e601d49eb553795ee54d61558ae2aa63152c2a48c3aa753152c9c94269816e0dec0c491312a6209a49d455338a9615246b6553186f60624a97d13125fb4bf41ac552d901e1672a88c5770b39542ea88950b15e5033633580ccaa5714ac24c5529a5924a5c1ca83911999549e039806b0305549656182ad1591548e5f982a917c1548656082ab1585547e2bb838b0f4d0c261c38308aa3b0ca45f8551b8aee0692a8cd07704363d2aa8bd2972a2b0ab4a89c2af17b54a5e2bb838b252d544615682af15b1543e2b984f4aa1b315c1b68ce6aa170aa456f5509a8de541e8fd92bea8bf1b34a2f54a388ae03148b754978aca525a8c0ce530b16528c32d9180aa0b0e341c58c4ea9471d3ca51833b0ec949860c2812724c251ba0f9cfb503e6474e8e98488a98b081434b82a0a63f0dbc3e891171cae4c7c05494c4aa0744cc3a1550185665342a7fc16904060c7aa7ec13d033d46f62b391bca987530ca7e85d69b974b8c6e554b5a96a34ca189c56709bd045e1898116859707dc01085c105954b8e013802101fd449689292e30a8553f61a7802b01fd53ee24b8442a9f319bca7bc6d50e9553d619d874c822f045ca79c6b905950c2e1598391061506661b38553033153c60c2818716dd53be2b284dca9db14a48ef54eb8dbe40a2a48c155292153a61bf8714a9cf) (ReplayFast.packedGroup 6 0x1d543c895568eab359428a8d7c8e7f2f3c2888bd283272f343aa88d311b21f443d281932aae1cfc3c8d56d046608c41128f328e7f2dec32cc2a9171d09be01781a50d3e1a1434681090386282c13745d382861b7c987938484db4cd429042698a422dea129c36b04d10696017825304da0692203cc131df230a2136c0c5116a19ac24482770c6a528c81641a584a600bc0d286a10c6a18a431787210e4609b407680ef01d2082c2e98863080d174e314802f0c5e18d4350858527ba3844ac2833f06820d0c97f8e0d0bae006c90f81030911101e391863508ae220c9728495254e3f0a136d2010fda04247c28e7f017e487a0d2c02f0f0e1dec12986a704da03bc07681c302064fac06d864908ae4f0c6e9926b0e5645b422582fb093251ec35f8bcd103215c40c1814d252a0d3c39f88c322260694aab434f869e365c2888d90869f145428b8db284db00bc353825308ae127445f93ea84a71dec01785d303862f241bc87870ee2094c35087910c6a18a4390872301de03a4105826d057e48241778e2b04f109f652d8a5f0a22295a136d31901ce03a407780ed01b60de481e810304f20d34a7582ef025e05ec01883c125f609f452d826c84fb297c5068a6d27722632136d5292a32260c194898884a700bc3b887870ba61a9c32c866504a6039c07480ef020609b4517840727d63e8c13e844b2ab60d3a203c12f02be060a1a7c1ed2aa909b693593ea84a719240f581c306f212741298109037a111c05e80b304da26dc6e9834f068a0eb49e882eb0e3a05ec18f434f878254bc9778407069d26de129849d1b9e49a245fd2010fda04248fb8e7f1cc6113444245d38ef600bc4db86a11b8a174c45f80ef01d209ba517c1430dbe4aec9c284e302be45aa45fc1c3093a48043f681091cfe398c45f844d0812282e00f801501ad22fe24e83c10b0a4f740439205117e1b74a1449b7805e1a9c39187210c5e18a40e1911f01de03a410589b710c70afc6e58862936f00bc35386290386447c07780e90416040c07380db0ef62f240de87230c5e18d43c38771141616149ee8e112b0a0cfc97f956b0bae077c17881432ab2555c0ef8bc91e7626dc28b84212a3e28ba4dbca63149e253479689b694172f2444192a72ab24b947db82f1025e555c505803114b64d646a44a5b8a2a145c5414a0b94fe29a452d93b9141529fe28a851714fd4d6652989511e5a26ea972c019027e4d62953c1431d0a0bcc24c511f8d4e1c8c390862f0c5212743f6810907824b949829429067e035c97f80290bad41ce9fe81969b9f0afc15083a11b9e447c95380d6810f04bc0434f3b9e7641cc10d8f469e7708c479d558d8aea15dc2b98c4aaaf314d424d553f8bea0fb2a28c5750aee2b5a9f1d1370a41443e7828e57069a443a8cfc38b233d4f6e14584e4a68f148456f5287999a33a49dc8ce2a3eb221424e48bf878247dc20288be8f230de435093cf0fda40f41e086150c5e1c8439193da8e8f0eb41ac42538a6a14fc24f4173a79e112a03dc5850a0d00be3c387910e8e05cc017859103a604ec0c1807b0d3a1a343428253004a09be10593ea84a70de481e940904a501ee1bc849d24021a9c1e0807b033e09bc9a347918e8e05cc01785910d3e12741e086150f0e1a8434f81d32a7e1e4439191b48e8f1d1c0a181730b221e1c36f81d3261e4a1a3a3d1f50e8d4f3603d8408a4e7007c00a80ce8e8f55e49e68173005e1644ac893e3093a0f04900837b0276060c0cf878d00f61d1c39586cf0dba514494d80b9268a49caa28c49d1b8a563420447478e8e5142ac9c6230bad56469e686a6ab1b12741e0858523ee481422f801b01a555e69e681730b224f8c0179201089a0dec09d819f1cc61a9aab8cd050a223422a24cd750a2235eaa18cc792772322a9e6c173005e16449e693e38f0e074a9e6c69f093a0f043f6837b25c91e460f28790a5cb1c8439193052b094b0602783e89a9330cc6cb8d9d27723522917d1f70811398e24192e48f230d3416187909b0f0c5c282425184a2191a129c379207a398c17781ef279905ce01782530d0a1a3434f817284a7094c017858d258248bc6c345fb8dba17ea6c3d3a3093a361c9f552c1a5820de4314862f0e421c8c350849f207a14e49edd305273d015602a83e68bf707bc2fd539f8bae092c9ed522f8b1a483c96093e30c6a127c226845d28621b7cab84f3fa73e3dac10e8f3e84a75124129802f0dbe55e434f916d2b1a21ec463922eaaf3094c0179578ab1b1e3495d55898b7e1022abcc58d0dbe127cab8c14305e5512612986df0c6a11340a18fb505e10bce29c852b09c1094e017944905e61a742c6849f08ba483c24e86a10ef619cc36e85f30e564f443c6825285e71a742c6849f08ba483c96086a127c611342f886730e8e0df4ab890330036014c17992a4aae70dac0ca5431a06650c436786dd0bae006c1f6555faa5a235a746ce8d0b39554e9118872aa7b15d492254af855e2bb2a2dc3a3295d51263c3802f2892516c8fe950aa8b71634390869f28b6127c24e833b0a72094c03d91dd1105534e22f849aa8b718bc391869f26064b041619584a89300bc31a86a723fa1a140b9c17327d550c617893d102f6094a9e8c34506760bb20b9d22704160e8c0b98252a79b0b0c9154d87a292361c4424f3d8422089c79e402f805e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0a3c6c1df0bda1402304c73b0e720f04ac945e5806e11b444b45e38a963aaa2dacde5085a37a228dc4251db1140639d87390782527226ccf03083e37a226ac4d51bd23b742098ec689ab13546ed841d1d7d135620784291bc1124e2498ec708463bca25fcea908363a82249c427085a3b0a23fc73b0e72077c1df85f90bad10fe2ef84c308da0f2a1f9c5f51e750006206846d0bc20fcc00083cc861f0d3418743f186fa157c92943d19026205c1e7c7d1222e203c149c87910fd082622b87e880b717941e840458d9222a443040358e4200d402280530092102c74182090526016c8774293883a10bc87542099eda3da420a8f62808b00d420580050e3e1c841e78045008e064c82490290e160bc4271829304120fc410c908487e3102c21091011fe641ac3c682d90992344a104c2250419064e1498192806b1c8401a8209079f0f3c7ad8f6d08423da21e7c3cf085e10a486d43cfa1c2109487b42098e4200d41e7820904620012104c7211ec61c846fe8e1304123d121e7c3cf082a10747b443cf9eda016e20c90f6806b1c8401a805b05270a4c870840d21ed0a4e1f784152301016e01a872100b6064c0838fa880b700d4390805b0327435487784212301016e01a862f000a1c7c39083c120923ea437e870b0a02064c0828181039e07340e184e300b648ac902405b83be09dc178866928c2016c4a089e5142252c450b41939f5218bc82487030e161bf401a80050e3e1c8479a810520ae412428083c10302073c0e681c305e2518414986750d3648ac34684890326016c5078a1b13a6129498342938d52483c902864900b6283c4a089e5142226bc252906c80b7102c3c683270a2e27ca01ac62f0816487c1f480350526016c18bc66b2945016e390805b00090a4e3908fa914b2422c104c2190009016e82b82251cea39c421f905a806b1c8400280351e163c3c10c822521323e848354035882a1c8477d8eff000a08941068e090432424a002c005079e1c8486180351ea210bc85e40359d6e3aec21f90b5082a42f2002c721000a3d4401a817f202900d63908ebb079e3adc0028f51087e42d431790c30e3e4334220851b077e184c02d806f0069016e72e860f0c12420486581e1275a4a2c6c24035a102183c72e40058e42430c18b9015006a42d4277805b05263ef41f8882d105e20cc3dc82f50f5e020c001800501c6056c10d827f05ee082484042938e420f3c85e90c3062e405401a90b509de1c7c866862f0c6a146c25f885f233a20747fb90810c12056486540358e423aec1e78081062e47cc7099081217a1c84309862f079e0c5c21d808123e640ac9dd8463243e3adc75d8035090611fc86484d90a02102403b84931f7a432c30586370526212c33d4035879e18bc21d872101020c5c80a91f3243e184c81593bb09aa158c02d8eb71d763e4c8ba803508fa020c28087a908121ed403b84931f7a4014865451b8976131c90f80531fd50c5e39083170436420225fc4ef0a350f3e39090ab21861c7c86684bf1ea20f3c41387af006e482410d90810106016c18b9014897f482438f8721219a42ac2f190c321f642f42da8f9308de12fc1e5481d8c1e46aa2dac72124121c7c85590c3008616d486490cd088e411c02088c510461efc40e821121020c5c0c0901523c63faa40ed0cd088e3a3482345b58e4242f4904871f219a42ac2f190c321f611b41e588211046224c45692110ca616d436482cd103a521c823481d8e421c7c86190fb219a42ac2f19209217a11b41e588211126484432985ad103a4674309821121020c5c9d690150e163fdc88e521184aa098482b9046a4131c8485590c3084242f28fdc421082a43528c0d0db081e43aa88fc32b28c5447682490b4a03f144470b478da1de1e347c0901f05fa426287dd3a5219941ee9ab9244a0e715d4aaf9244a0830474271502f8a7214ac26e4f358e3e3cd27a7c57f240d3d0e29885a69e6b0604271422b84563cd47a782131e8508ae820822b043e40ba820d041042a41ea746c2dd03023faa3f3c5751d190f463f383d0a0532214800c70b1f013f3e861906b04563db27e1c34707693ece1b893d107693e8e1e4851721c13cee2ad91189e671e1ca074f2da7ca47ec0d34eab8aea0d8c2ce887310ea233c88b92450e821ba49db4e67857e40a2715c2c31d55373e3bf926e9b971dac8c04dc586ee1e0c9b14db38efe537a6cbc3a90ec510ae1ae8aac836315342a38ab7085606c46a4c66718271deca4b4bc5a27a1b0c9274a8386ce065253fd22f093929be1cb849094d3159c93c425386c2094a531c38129f1293e1c892ea896f0dec80042c9859212da517c35303d619241a08278941b50ec73349b78afa4a4a4c4c39321f522fe2068fce90c70e4c666481986c241ca3cbc39712f11e461c48fb28eab15d4aa9859a8e7f16149084311871a0e241c38cda84df3d5c2118f6a834b0db43a041938a92151c537417386d6065a04fc16d0f2d00be0d2869f178a069434f869d005e0de481e93eb0cfe1a14346922704160afc01293392812490c395402f834a1a7c9f5826f0ef600bc0d281c30ba60424346809f015206f40e686850d3e1a7433a877103c2489c1058dd3262a51ec012817310f647440c194091f0a14d429b811d0e563ed4374831106b65634abb834f03261cfc88e87d11026) (ReplayFast.packedGroup 6 0x10fe1b893b0883f0f041e28dd6879b1f4488b8e5708e637e210fc21f14e500fe249803e81db0f041e1858d01da126a1e5c38d076108d61b787d1222e4e6472b421f8fa2445c96a93e482b30efc1e0808f088900fe484821f14c215640ac803f0b3a15dc0de898c807f0efc43a87d1222e00fc9f2887f023a1afc2718a57046a435a0acc15906de0efc3e891171cae37e405493990c9212245294159843e29841e083c3078a1f7443a815914ae407c52f858500f6126c0a680db01da546c4c64159877e0f14174815909b90ba61e0849510f61a2406d80ed14da13944c642358fa2445c9f284c910fd087e0e7890882b3137c031c6bf023a4c5a02ec6890931015e0548e46807f445c3e883bf10fe4f9435f811d098e138c52b403787820efc217841d219d000e02192f88003000c752800104663bda000c0370001002638385048007000423f80030c3e18648ed40038012000c312800122da3fea01dc36f225237e2004c0010bf200fc28691db000217e41df873903be48aa001c03f0002000c22080570bf20efc39d87391d5a086428d8e8a800700fc02b800300023fec7da841f228640b4004866b1dc900260a184bb059a0d0c1a882ef0cd600ec72080091e0d015e00083c7087a20b201fc03f000217e40ef80571bc21e3430487b91bdd015e01f800100ae1fa41188ea080af189402b403f87de1cec00083bf0e7217e428d800108fe00fc031805d0c221eca02ec00304363a3c749844700ba382a031c3ef0e2a37ba01fc2350f7100de23f878d0e29000e324800108fe000c3c6861b0d4d000e000847f0e2a00042fc83bf0e72077c91586a68003077c00080630c12176401b878d007e000c20f81590bca3b2a0acc235007d018e01f80010f1a08d43d9403780021e341e0803f097e1ce40ef823504363c4474580630c464922000c03f000200dc11a8ee0806f00fc0008ebf006e000c20f81591dca178423683cd1042224c10f8255241a0ba4773421f800200fc2f6873b0e72077c7db801d0bae185c740821f1d4100fe000803f0f1a476c174c69f1ddd0566000878d0d423bba01fc03f00023b840ac87a923b5056610e8e80807f077c0ac843f007e37cc2f986090f7100fe01f82e91e3e087426c8e8e85d30f0439d873903be17cc30485d70c360874749403f83be00fc76785f30c12194a01fc5ff0006107c2ee86271116207c71383cb103600fc27682e909450f2e29f85350a5a14ec306403f883e17fc00185dd0c4e222c40f803f09860f2c0c084d4887f05641e08003097e107c39d83550e720d2c0ef8f111d9637bc22385f31c3618242eb846f1d16186c78a829f051233ac0478af682b30f04001841f0e761ce40ef806b00ae05647658f150c36175c2fb8f171e0610fc41187bf02fe06047268e3f1d5a0b6c8f1415982b216b2329ce7d04423a722d6c2331d3905660ac86490d4e13663468dd282b3000c23685db0c920f0425f841f0e761ce4296853b03be1a9c30d85d70bee087474a8e8709ba10fc2618159104216b444986ad0f0e194c1578d6682b310fc40f888b1ef501ae324933680c71cec39a94c28007000476c878d00c50006000800300c73bdc1198ea480070fbc8ed80010d3e3bfa000c827083e1364001869b0d3e018c23680011c66056474c82191d75018e40e81591d1e08647584003904e000c236846f00c63c442238e1a80c71364413800308de2182001c4d91066000c2238e1b109601ac6ff40039066136441383ef083e225c7888e1b000238bc0ac8e8b043637bc08084432a8d00062f08063094e22fc42288430006224440f919d0f6a000407185ad0552194a44bc4d9106621861f7853f0a6a126c035c3ef02b22184026821d046a374403581011be1218610e8e0a90970fbc29f85351c3120ce4258827097e107c0548355068609e41f788331e22098c2218c929097209c26c841f0d3a3c74419c6030bba38123d4c53f0a6a1ea2413c4d9103a056473e82191d3920761f7853f2af11ea60ac849a8e2b18448ed460d9e0e111c70a451ba352476a01dcf110e3e00ea276cf21088e388226cc3ef23b51356236846f094739042238e02892718d4976400989da0024306441f8816128c20f91430926135420c84131d8513566f2840d1bb5124e251840b083e450c2498de10a363afa20fc40b083e40b425f441f89aa107c0288143290d12fe25f84470a7e14b424244bf8a7e14b425f871489ab128c24984d91ff6135226cc52d0a763aca25fc3550686392220fc41f0946124c6f78ee1083a136220fc4a309263ad46f2841f1db1128e3d4806b0a6a0094249873b0a7e1ce40ef881d097e3b842f684a30bad12fe3d4849300de3a0411084be903b1ea4037881d083612fc1108e86897f124c25f481d8f5201ac29a806f092614fc40e88270947184425148279d160864756481d8f52009439d873903be11fc2eb85ed1d96103c78147a98816011c048849306aa0d0c41385b58b6a1ea476e840d1de51ea6210840f1db116d675f8ec3082a3b1a249c40b0f5220742da882d0926102c40e85b52a9a0d541a18826905b55343c6835506863b2c413cfb5234a450a40ec7a90f1a08d476587e98f1a077c2fc86090f67086c745478b914e22ac3c587b3001e02c22dac78d0b6a37ba3dcc21d1ba11ea63d483c709251ea63c68ef70842)) (q (ReplayFast.packedGroup 6 0x30c1e183bf01c222ac2b5956f090e1a7487c8229088e0832070c5a50186017433a85a301c2153401f8f3112c20e640df886081c301742d18575018619d41e183bf12da152c798859d065a0e341c988751296251488b87430c92502c4ad878709b9030e1e183bf0b4a030c242956f0912064c070821f00ba25cc33a83c101da21ec49888ef81b6454210fc1930152151402e867501da26a20dcc49314cd030e0dc821f0cd619242d2805d0cea24d4061892b124a24e446991170a961d0c1b688ee927315d433a92670eb60e5c3468978926b25cc4b689351262152c1b6950324cd06e607685a50c9219ac10f8939037226d4492854b13461d0a4dac5a50c9219ac10f89390372017446188cf136a273c52582ab2692278a4dac6750aea1d6c1c683970d1a27624d1c36306da26d249cc05d0cea25cc4b689350aea152c1b6868d0e8624e446183972445087e2d285911346087c07689249347153434d869d0b4a017433a83c1077e26ec55289a307321d548fd92ed14cd26ee2c8821e9353064443085a324ce00fc46989c90fa205ca4cec103137d2646000827493070df4928496786d6098c0cb45a38b462a924b0ca4503ea2a924aac5750aee26a249fc00106aa0d0c13a491f86ee4fba474c8551e620e64474490986e20ed2462c15527f522fe2a6854712b522ae1e183bf0d3655ba453c6bf104d228e4208876912f11ec1d848958eda4e6a430c8611261224688992be9117199c9444861807e268a02ec3c10786162c02e48558a9a15244aa484b8db21dfc882483387464a12189c13d062520b633491568e2b199c8ab43c587820f1438a4827870219a43a54823870246b22d2c5690b49208601b849314c1207ea378855099d030e1e183bf0ad6030c243481d827a53a23d4c2bf0f51206e3c1866924dd1fa60e680908f771b648824313877e0f1418947b98706067a3d9c37124751ea636c837d05dd1e3615f83a528211c562c493d68ca7449c0ca462587360c62306c95114a602bc4dd451b871a124226cc14d0dd2142a012c0370926146c01b802509260714512441f86e20e7c1da4025804a107c01b849313dd107e24984d5006e0efc1e28a61007e107c4a88a690a96136452b85ff90ea445c89e45cb8c1a166a012c41f007e13541df85cb12ce25842a58573004a204c40b9117101e4e4c2cd86bf0a224a744ad402586c600942f2c32928d5172e0da81c311d2107c2e583c51d7a17940e18e590bfd1836249827c8bff0e2c2a5954b02aa00922f2c1c31235172e26a85fe89b3297c13e9544804b179415f80250926107c01f84d5006e0f1453089510a9615d475e91b504fa1afc26c4025857e00fc01b85cb0b86009400e849312a229b40c4837b02761cdc3048fff05d518261d293b28bcb00fc2f2441f807e0f0404f841f0bcb25140e188fe883f107c01f86090bca25cc0e1892a8c1300fc26a89670bff070c48f45e58aea152c1b1803f006e0f041e285e527261afc194946b1022444c46792450dd24774285872b029a167c31a898c8bcb0f0404f841f118623343d285e50652233c88983c1013e107c4a28a1f0aea49140da86e91306142c2f9c14d0b3d1796a3583b1071a287a2f0c6df25391776374953c8b5b00dc2498a248b4b0f0c1df927c8b4700fc4b944d587820f0c2c0849b09aa009401581cf0382416228dc03f12a113be373872e898708a41089094879b15fc283419391c600fc49240e391461eec07140378a36102c01b8193079a13bc012801d01220f04261451b83260f3401b840b0782009400e83bf081e109c21090e70122041c0c086a10e463e647f690e90912138c262847314e5064e1e083bf032513be1e083bf09de434c21690ce89df106c20a90d889db157c2bf85a6879b172c2e183c1004a00741e6800109da3b6c8568fff0432421a276c01d004a0f342e185cb09da103400083c1077e225485b8fff04324232276c5c3003a172c0008025077e3b148538fff0432420a1e6c3c1079a41541e0822521590f361df83cd081a083411290b6879b413411290a680b71b5c2764037806e0f32020c04100b513b61df83c529dd107e2c5841e879b0f041df83cd1eae3d7c2068f64879b0f041df83cd07820efc86b841321c913761cd83b529c60dc44b6913d127d13662cd885b272513562c08e10807f00fc10f83c107860efc1e281930b4a168c2da88950a8500de01b83c1077e1352261c105279d087e01f840b0782009400e83bf043e024408281930986136486b90d1082e4f3c86e44d9878213642068423279e43b226cc3c121ca10449e790f289870f041df803f043e0074012840b032602440bf8181020a130c2108427081e4f3c87344c387820efc0c984c3219e405c20d84ef21b21c8c01a84e30a16296c54844c387820efc20a842d279e434a10fc03f07820efc10f84c309ab13547a984151ea91356210840f1eb9130e7b283c1098610347af44c3877e3d5a10fc03f07820efc26a821f10ea00dc28f83cd884a10648684037885200da10fc36f077e1f4488b83cd1cae37e405486490912243c0de81cd132228ac2bb84c307a2087a26ac36f077e247c0de81cd133a28f426188130fa2445c72b8df90c920f34054848914f10f3601f83bf046a0f3401b90d6898708c44e044bf86f2399a251d3e3200511fe0ed81dd0fe5) (q (ReplayFast.packedGroup 6 0xc94a704a6786e244e2078c2a3287603c2068c01f002a0342530c58507f2474252fcddd034d296e2f09143270929663988551101104b62b6812d033d295e7b7849d029a19d49a6446588ca20e2529c9cf0ec9292e2b989ba8267009c01081328e1b1c4c3868500948b1534760479f8aea151c3cf913c947b0fe403d4a2b8e061b2c3478a0c944b1444255859920a6133a50fc247016e03d493240e381c619ea329c3610ca6064a508c7d1222e524a507d1130b3d28362c38760903f1f4488b93e522461d02349c553024e207a347c6930d1e140235cc6130d7214024f7c08d011200c2297c74d0a4e14bc3b29131062921ee46391de8b930df436c944e8b8f171c15f85c90b7e21ea4f1cfb5209e12224ecc381299e298c8a3865d0a01273e30c91470c7e14d217cc7051dbd0af631f861b0a01044608882f9057a1f1c0ad46398c72026423384a70ff6210a4e4cdf518260cf419d917b0ec61a0c2eb49bb8a8e166a4dac8c31196444c3d181a911134f944448e56932315f44c849a38f9e230c4d149a987ae032424349a39cae37e4054864922ed26461cc9113119e13943ad80db0cea46ba17fd0c322060bfc84c498d86a21cd41a1800105d61b9a3edc5770fb616624bcc58b08ba1a3c24f4973809e398c1f685f50ea1007600e8e2a82670074099496d803a4ba24b0c01d273d256e00e934492ab0074aa04951803a372a4a5c01d28bd251600e94d48ed300743b4474f803a1d3a49cc01d285924d600e94329263007496f492b803a4d820b1c01d02c5249600e9204923f0074915491b803a38da48bc01d27a5243e00e93ec920b00747e848ff803a4c2a078c01d01e123e600e8fa691d3007498440d9803a0362471c01d27111c3e00e870e917f00745064315803a0c52455c01d1dc5229600e924890f7007492c4687803a1a1a42ac01d2485208600e92aa8f1700748a74617803a4ac22ebc01d2549172e00e92b88b8700749514135803a04d22dac01d247916b600e91b08b4700748c64535803a45fa280c01d0bad00c600e803089ab161c381876089271e2c3644485809201c421e84090a1a38341f442e98a9615d417442dd895615445e242d980920f9a02dc05b05b200041198e5485b308a402d41b9a2663ca202dc05b02b300040ac8dd5044a37320acc001044e08c472a405d8e460bb202dc15900b605fc0c0805d0086041c52c872103721c8c16c41b98a7614d4284800106a20d0c175848505ba06e47304485800206e472a42dd86960d4418c800105ba06e472242dd80020b740dc8e6e85bb0c042788d1480bb00041a8834305d6016c1aa853f0a5a14ec13986a100ba122c2428d4509be0b742f482d918d631bc1e48ec71da2131c71e42d980020b6216ec53b0a5a137c39a800106a20d0c17587390dce0b7416cc2d91caa39b416d8e3485bb31ac4d685010b690b6672182d905ba38ea242c52d0a7614d429f916306aa0d0c000827306a20bac39a805d091635146518c6d16fe137ca588c9c878b36745e18d2b2962364a189d4b1185909f60828a7e84bf185c9d641b9844a084473c4159800239941128eac81873804353405d8002030c02e8e688187098412f8e1e80eb00041aa834304e647340ac405d84c6381a02dcebb0002089473a403f803a0e8412382bf22424c6c0c78a2f28aa00c403a948a806f007405a9516805700ac01b8f9b08da3e5201bc47108e6435a015d0f51f3e11bc86f4025a8de2f9200ec05d09260074439803709aa20840128955005625441898a570a8e030c2e5402b803a21cc01b84d5104200944aa854d007e166c533805b018609f200ec01d09aa20840dc9113078a0e3401289550352036c01543c5806e0094249898c8373124c2424025836a0f140dc802500b625b20dcc037007e06e41e2818b0e6a15949fa43c5837a070441083c51cb206d40de88e3037a0f1448b891b036a06f40e085a3104222fc00e838d09223b0443988cf1df221d43e886e928de23fc41988f8803b00742d644d98a9a3b0423d81928783444c467859f09b24912135d29705161d52061c0c304d5064e1b083ca81ff0e6c810404b873e247a015c0c30782127200ec01d039a07140c9401d81fe0dcc2e1801d005607143348dc50f06012c0e6887a80970dcc0e6804b10a921ee0fb91b890c3030413948559ff20ed23cbc373228118363b791868ba31dfc73b422f8a96069210acf37042a08bc84e45a5914a0894114821120f10f0e3c383bf8c6a1cb217dc0ef054103fe0e680c3077e03fc1e081c5289a0bea07fc4d51042124c1e181cd01fd0f0e06183c309bb1e1c35443c38786124c35081c5006e007401580d70c1a3e721e1c0c30ba2170c35586a70f0619ca174c79f0e8505661aa899081db3cf410640e1a046086c79740c38186135441040c38cea030c26e815901da0ba448780e112090ba60ac84dd018619d41e140ed81862154076868d02b213742ba86752abe499c3cb875a82b3169407680c302b20ba401b8a5290ab070c42a42e982b21a342d284dd0aea19d41e08549094a26348c192670eaa235c3f182e90352069c06d814d1ede09f4a2b80250dae299a0acc1590b4b030c24980fe89bb137402e81591255168e02e892a89bb0174242c03714d9111e1b88fd4878706fc0e681c511d1087e837821d206903862a481f48187) (ReplayFast.packedGroup 6 0x52e01681eb0246372ca56958d0e620d840c281e103c607940ef953d0eb61ba40a588111026444c3e8911728ca168472b9473275237e416a80a9100e097418d831f1182408c19d814d04e60a3c2cf8bda82970d8408fc32b076100b601684bb00c607ac4fd89ff02ee047c439887522261f4488b85a12752047435f832313ee15cc46d81d5024625ec1c581a90b3e017c0a88888823f05dc25d814b023e1afc24693a88297078408e85a102461f3c68a897b2226233c4fb838b0b3e344c70b84f1074a373208fc1770e6215341b08185023e065c3e787d9222623341918df913ee15cc70b859d0a2a27b4091925b12f627c42cf846709d620e208fc17706c2047c3e787d9222623340a58323864612b488c870b12f6149c2f98508823f05dc25d8361091a047c6fc448d91b607840ea88c32226048c68a897b13ee0e2c2bb81a90b3e017c0a889b482ef27941948176823f047c0a5c14b13ed05de1c3854d06c22f04a35803b10321afc40988170c9202a43e8880f0b4204740bb89f10ac612341e98a1113da27dc122c5151c2d05de1b081df094637844d6414b8a9a15cc70b85150b3a27b49cc925b13e1047e2a694930a4e14b42b1811f13e225ec2389510823f062c2e685c502ce060c2718485240d00b62e285d50dce07ac1b081e10d2600b454489ff28de1f444098875203e2a4c0bb83b1064a345450b402d805a006c0a5811f13e60d84122897b024627941c3858f0b421f4440988c986520ec22c7c24512f6048c4f2838706c223245e083b1098e0f4426c8573140a27dc1d5c3ab0e06059c8ca93d90b1d2326122897b02460a3619489e4848b0d840f081df071615dc1e883b104320894157832920623f244d689e5098e37ba08fc02d0036052c08f412383c2079473d411fa9620d84195893b023e16843e888131281047e19594b10e620d840c281df0246047c108904305aa250440888130fa2445c72b8df91226444c46e81d513260e2c2bb88c90352201c032828d012a097412249419382264c489c1bd122524ee0f081df20463f6483e469380c607ac54c89fb29622a120bbc38b071a0e1c4cf8aa102ee285a1bad26d0b4d0bb6255869280c707ac49d8a9100c60cec1bc81cf06ea55a2031c1e503be0bb403182ea9277073c49049378b0649ea18cc8112226233c4df41eb83d60c644a081e103be0ca400285a491bf1e1475341eb863225044b4836303d6077c9c2893b064a2a444b1838703c20ab446f893701d624b42bb8a5f076205340aa881112ba444c4678aa5137e25ba267c32505ff0d8c96c874083d7133c17f872303d50bfe4b48d8d12de0c644a0836312ae154426786bf0e821cb417f863512990bfe0f082ff0a2e258c99a8dd6899f255c18c894112d2133c548893b12c60c943619331129a145c86044cf83ca077c26782ec9b1b363435f87710e5136364b489570aa20c644a0838712d20d8c3a088cd0f4a0ec418c8329128123262bb8a5e899f0cec1bc893305560dd449b431992d20d8c0f081e51cf624b41c5831912c6133c6c6431983c234544ae81e51cf624b42bd838b06c6077c4648957270a24ec18c814d1be50c662a581e103ca0c648e4833b074a24dc6f8896f0f221924a6c4df387160cac52f4df183c207948e48937055640f44994def8a960e2c0f081e50b36552c43a814d222e0c64a6c833b0c9240f2464c54b0af607840f281df0a22166caa58875029a445c18c8741227a0cec35f82ed1275133e0f08d1512ba079473d892d0af6077c54883790c124e1417582ed12de255c08e86bf0aa212ac3a088c31192444c46788511e524c742674d8d855e24ca5e0d11b076126fe272943f24cd05de1d181e103ca05dc6c648fb8aee15341d88819102202a488981a901b6042247ac54b0b3503ae0f081e3074e03aa3f4c5750eb51ee63c091588c4b016c70643b387520dd60f081e32595098e2b687b884c3505c0c9402980520e745e0422b919e201c142875a819f0a2c1448fba805300a41a19138805300a40f58635019d07ae0f081df0b49033e00d80230fd100a60f5822b00520734475402986ea006c014826304c20734067426183c2077c13080e104323de2115c1e303ca0d640e689be83d707ac115913081d703ac14e421f83c2077c10f422b86e20ecc47a822b039a077c475817f03d2189447d8de9864e411a115c1df03c216940f1822b0d360a7c5e0c1cd178123d60e688f4937f006c01180290312033c4df405983c607941b9903d00b20d62436c3730036078c0ef802910da40f2460c1e103ca23026eec55b1ba31e148ac4a9183a2073c3be89211522073c4804a91839e37746e881c711be1e146f48927152223c615688f09bd30e2c0f081df295a375493387dd0cea139406d828b054223c26f2c3251bc34c7ca364ddd83822392030c0610305375688b87d106d237526edc57f0ab6169a6ebc1c1038e24b26ead46528e937460e788f48c4b07840f286249b9b3ca45024dcb87160e344d2432383c207941d181770e160c8a6a2c327065628223bec77d0abe456268ac16d0b65344e2bd81e103ca4afc0d3934f13c92f1636b9118954b161ca654a9d934a167c54e4a918b0649d253cc7010df6175c6094a73864a0c2a299c65514e61d9c2938533228e0cfc3234a7386760d1c8a3852b0c8d1c4e3898a0c94db)))) (q (q (ReplayFast.packedGroup 6 0x172e01188e28b87008c38745b5804623a218ac0230629168e01188aa8a6b008c452450180461a1a146c02310a909f601192c283cb008c41041e380461e2a0f0c0230c2d077e01185d682b3008c2e540e18046170a02ec0230b69016601185a28063008c29a402d80461402014c031004700b401481cd00ba016401481e103be16944c985cd03c6008c4f48a9114720384047869f14421a8413a89b303d208342528a2708ae09f2070c1e103be4b14070815922620a341d0898c80bb01640f081df0b4a264c0f2805c868718d490f405986760d0c02c81e103be16944c981e30d3e0a7c4c64029931200a4480499f8286266697085392299264e0f081df132608641129034932707840ef9047042242024c6c98d005b0abc016498d93ae0aa401645618ac237424c4c255005914de1a485370ecd23e6109909c844743148408217208d085610a8f37206a088c837486f8afe237a412c68926c9171646791130afa17140d345978a96165c89e450f829a143a31dd113119e512c2e2d2351e510d564a5898c86a712b48f890010a0d0c3e7da813580a2138a00dc68d02fa161400d830f01de04d2187c4ad05420c3c7c08989240d0c3e38583a123e20a8c187833f06a60d54437417d895a1614004c403001104d607d80f5003637749a0868d0b0a18ec385817d0b8a04d40e987871d3d18ee07d80f5003637749a0868d095a16148f885050c76262441285c5026a264c2e28dc7069a0cfc437c24f290623e44a5862f0e5517161a583551b8d04d625685850312159c4c681351f4a1f0c26f845d0a0a0024437417d895a3e0400492f280374d0434681e128760a841a4834b073a03bc706817d03be4e14548801a82fb12b42c283f923be18d42259207092a1aac0be871d2231006e2e2801b07d246f40e94993873a074a4c6c567026a44624c4cf811b0d2616355863f0d5923c6086805f0f110c1602f80950609185616292708bdb23c482b85ed03be412430a93dd112d25fe37f82c7063925ee257820892eb18bca38496f8e5200d4397496987064b1a2f4c5e90bce1d224b1c30102b525860c685b5145d25761c685752979255e13b894d9ff612224a3c0db029a3dba38bc5870e2d250606d9440927754f449cc6e9126b1dec7eb44eb89d62022499c70b0c7524b63b893270e0a19f4341894b0e51249e3b58a790dae272240ac35d102923761d088dc924b1ce44c649218ad626a2187c345061d1c5e0b687169227000470445338eda14ca35cc1e50d71243e2b28bc482670064099487b868e21ea17cc77305f123c62f694808cbf197c96d48ef86d64982475c36f292523a639a936c8a470e3c2914815864a2052472c36728e52376a1d893891b70e8449a48c98b0a2492460c57913110b9e09f82e680ab556c02a4897923e25821d2c3a5121d21ee1aa88e881b31dc406c46459c1a19140c7818d080a00dc01883e123351c362c3870d0ec921b61bb839f0c19218616386bc8d2712b451e460d8ede294c30646258b0a511a2c9c76b1be9163e36b9376890351fc40843b387061db49b142718dae0e0c09e918924b6138c8e68262843f0e7c3ba82a483d74a4431240ed9ba60c7a075c247259d030644b859a80c70314240402d8b1e21840164061819e3f0414390a0805b03ac2c781e303be030481e910d07020dfc01689d7120201841ca838f072e26145048e89148d01860ef8277207a0dfc4a383811482078c88680c5144e15645488a39263e21d4469827103c2077c04786350d4e1ab40768f3f0cea1dc42c9875b148d00b601682ad00c607ac0ef89e100c2276a060c0eb0b1e087c060429d8e6a533210fc64903c6077c33488f10d2607ac03182ad13c2276c72380a904e60de401680618be601844e940c18b1e087c33480a90c92290472389470182240210fc58f03c6077c139838106fe29044a3931f0ab21f7443a866b144e24040e78a39043e09c651084a50b3a15dc0de8984843f18d4047821f021206f43b880db130a139452340eb8b1e0a74436890101d626140f081e303be09c41d9827284e3077c0f18693128e21ec32480a904e2391c8f68a4090f703ac4c281e1207a0ece19d91110766291a436c58f10c307340e2886c853b0a742c745f386c2379214ec1e303be17cc18d83b31242249c1b1829d22aa23922f9c1e303be1a4c2f9835b06c240f433481ea8be7077c0f1869301d617cc496831b0766267c0318dcb134a4c7c4cc88d3102615d492281230dd223044bf45f383be078c3499241053a077c2f9896f13820c6c409931f15411a4e1bf88608be707840ef8329043208941958a1b1ca2393c8908a04853b07840ef829d06320cec10c8225207a169435090348b1f078401489b3055a23ac4d580eb076625d44e5858f053a0c641d08329135d0c6618c89c08b1f070c2c7429d83c2078c14f829d0cea23ba2eacf7109c9163e1af83611265123615994908453155c40c421f83c2087c1088229213903860f081df01c208441138f3880b3016401443238dd229ca18dc38123d90a366a2828d13d107561fc887a82ef0d842ab819482971444aa5402d805a27a2091c36f119101860f08d1503c207940308705074a0c6a030c12303d600b403183611b96052c08f89a52b1a372c1b081df1022204c88987d1222e2a740d485a128e6053406d811d00c1) (ReplayFast.packedGroup 6 0x27b64e4817712ca27a62a389590a92254c2a58d4912d527260bb81c3123a27240e189e9121a15242b981b511ce0ccc42e873311fa225449449e9924627a44d6857313ca276a4f4c1770a96155453b454f82ee27a4543854f14ed27a62a3854914e1279639883329393070c38a89c913b706d447349d9836a26824e4c9ad1246061c2b989c893af061c4e4c3bb077a1cc42a58809135f21d447a49ad82ee2472199c3bd0776061c7e9432f877a0eec2cd833310e60cc4197883892e725cc1044333877a0eec0608333066a3f4a4b9c4b10b9921b62b2886c8b2b0e0c2b6897304c6014c2ca83ed0be225a24d4c44121d9267603895890a1926461de83bb0e6615e441c498f830a1ccc1de83bb0ab2202440588d3119652cc3ac417783a205dc4d748f3a7ca15647bb48ed837e263a41ac1bf134d137e41a8e0c831f115c7d284ad031e063426f816b080a481a26fc1e300520f8426f4835831a063c1db83b91db63b1420283e100511ee64c889a282ef073c0bb477380b61916706864501d2267234bc6a90b071b2c28041778f0a46640bb4561928e13fe2788f2882ef05dc48641d588ae15740c585811d9203f48d791d10d2e4f3427f805b0a8505de0bb928102ee075421ac7770b061a248ec8ea30b4e125430f927e82ef05dc21a855b0f7105de0e081cf124624a44d4838d0aaa1cc41de83bb030a239c2be89db128e202c4048525029a235c46587dd0fb2499c794887f09ca05dc3748301051623f416d88f31e4623da21ac1c10ee610d44e481c7039e153c39983bd077623840c2836111ce15f441c87cf118605dc26389ad0e82248a21ac7730ac2265421a81c712b110d62be818703aa295439983b7077a0ee41dd855706c220e440489150f9e20d446187dd25ea400c27280a9138a036c90e8a8b021202049cc84348ac31dcc2b089d9030e15f43c281cf0a9e0ef41db8733077620e442684cb0d7e1f3c23181d511c251bc80188f713ae23b24f0c3e707ca0054ac449db830e0ef41dd855524ee1d7a4ecc1cf11cd275e02a90e093a71c2c4c041d5839e07524aac6490d45015e1e989550d7e4ad4817864900ae464a4e7c3f900f64bec7b784b3096a1a7ca7d870f07ba17324e5c11d015251e20eac1d50382239a4d7c1cf120526b61de83bb1352155c0e788390f9e487480188ec9353071c0e788e083ab1df40ea4947830e0ef41dd85250fca069a496d21b27951d7e1b189c0844f512c0d3838b1491075611389ad0ebe07543bb858307161cc40c383bd077624b440487dd0352036c3448ea2925b15142d341d583aa089c3af81cf135a102c2c88785125224b42a29158925b0e2c3988187077a0eec404892d11a61f7498e9244925b0d8c3988187077a0eec404892d05351d7e2be875f0ee7073c494475f8af6073c3bb91590a52246427ac70323bd0a6e1c585b90b62234c3ee88131e52069c90989c083ab0754113c1cf1245075627a81d51bba26a41c58581038e25644af89af128e15f44b887730e0653b42d341d589ea0edc1dc81d50ab616044e583f91dba481c76d90d11f4a05ac0b083db08be00a20eac4f503aa089c0e88a34844f0fe41dc90ef03a228c43b989cf149107561db83b9139252c44e583f921a243bc4e781d501b6089c8f392fb20321d7c04f829b143a42b417e9086844f0ee41db90d1071605340bf81a31ebe444c4d19033044e41520eac3f903aa29847b7849d206605ec3af871d05e2281a4a3c187077a0eec52c87dd0352251c0d349cf830e0ef41dd857d14ae296406d87dd09c9272e0e789189393073c48a49b5823a26ce0478182935f0fe44af49ad839e074448149ab81b621661fc8a5689eb15ec0c383bd0776073c0e384f510b2248c52c85590aaa25644a983d3076e1e148704859877a0eec4048731124513d62bd83bd0772216427b84f5029a1ba44d581c7039e248c2ac88e09357073c49181c7039e061c1de83bb0e62149440587d9119626b44d58183023a4f9447049ab811a26aa4d6c72b0d7e21fc9c989a893570edc1dc84411f52434242ec3bd0772055427b885d0fca4afa4d4c1c703a225224d2c589240d121630f848490e30afc438828d2041130e26192309333091c19e82c504ea44bc0268028932736dc6e08bd7296234d24c6d113119e17524c4c2471f7d008e0be856703120fe4011496182fa16142b38189095a14148ef8023880a016c7d2845d08be008a414c3bb077a2022257c3d30ac604f45348999105212c425781590172245c9b949558ac64c5c43f811d11964ed441449518c6a11324a5c077110525162ba8577188918361cf83770ad21832153c345054d24c62c0905c925b147443288b892571af48d985290a72122c81943558bde1904016402380460d52493c023124d247e01189608c1b008c306486d804621b2386c0230e19246e011892c8c8b008c3224917804627ba15ec02305791a3e011868e920b008c4e749018046276247fc0231455171e01185c6807f008c01f4037804600da00ec0230039225e011889691d3008c89248e38046255246dc02312a12326011894a9157008c4a2476980461da23a7c0230e9d229601188da90ab008c4984821804624aa0b1c02302c51e2e01188c88e1f008c48f46878046246a30bc023122d0e9601183a48baf008c48245cd804623fa06cc02301b1)) (q (ReplayFast.packedGroup 6 0x2a7c1c68733030a0ef41dd880b0a4a235c3f28fae89b707344d6435382da16cc04f938706a50e7e0818185077a0eec47941b78d7e48ea094c17711c22a6c3b584db036e05dc4708a9b0ed60e7c5478641133604a454381032a1227f436c8728836f05dc1cf8a8f0c82266c2bd83bd07721ba438281b7142919060bb88e1292a2a6a094c17711c22a6c2b281290c811a3e1b081550af6297a320c76d29ea4ca21d2c457232504a60bb88e11536162c4368a3b0dc21b944fe86d10d1e162c0bb839f151e238454d876d292a1d841d2899b0dd204a21cfc17711c22a6c3b6839e8b6b06f448e439f8e06161c0bb8765141a0d1419d839f075228ec4ee85b502ee238454d874d0a521af43a5817711c22a6c15589c70cde1a3a2dac1770b6a2a1c08187030b0e1d941cf8a3b2322285450688e115361afc536882113f916d60bb87030b0e1d941a4833b141a238454d8737095a15943a691470a861b8436882bd243514de39b87670a6e0cec2da85430c82451a48cc67d0a651d46337875091c305dc48e81bd02ee266c470857b25022a3a470c10302ee1de451d855907760ef4398818510721f3c9f2838b128e0534461881106de4e4c4e082db13fa1e341948a1489a3040c1db83bd024e13420c7c563031d1eae1fc8457279113ee3e6815a8207040c0bb89d712c9136e9cd8a14825329cc50a41038252040c4f444cd8dbe4af20dbc155257e461427d4129820606dc094894f00b6145428b895f12b2161494084ad12e215d447081bd125e40dc322887312a612942ce41298252040c0c389f08253040c266895f0ae60ef41dd891911c207344a481290ee21dec017897112d624f4399899106d22024461874111a62722094c10311c218d40db84cd12be144448c844d12b215cc205800b000e0ef41dd8129010637ec40481bd0fba24bc2b092bf12e24c4c4a141298022001c2d885ab0f561eb43de888f0252189c7fa84db0e5d2466081808f11c1133608183b907f24a0404f897112861ccc2ba839308ea1334469892f1052059c4e78eea8bbb0f4c4a8459581b6153e94c91f6899b15d439981870732251c414814d11a64e3c285447587f21d6c3ac86750dd224b2081c103038a11d2081c54f036e040c4fb81c3122a145c1fc89068207040c2a781b713ee0e342ba8733038606d448a88e70a8e061c4a38829029a234c2ee850a8207153c26681b71232040c54685170a2229ac54b83f90e2a18d42ca8442820706dc266854f02062462490c76b09aa186c0f0412d8706098c096813900510d560bd8262819302e40648028822b101403d41038b1615b439a81890ed6236c88292891ca624042ca86cb0daa0d5434788ff0a861d8425c871f004e0064010811504c6034c0818107089a29fa48ccaa30f432a2c28889ec8e2f15ac22b8a6112424f2c03980290d1e0274757454f899a1c5c2c78aa30a9e4a0448d8771152a28640da83bd0772268495f81550fbe1e849b484fa8e2f13340db858f13b215d43998717152a145453285610a9212bc53d4717895a2584011928f00f5133626681b70386071450b8717120615dc398854b030e20a43ee83bb077a20e4461939312521afc990891912364afc47e4717942e06d40e2854b134e261c38b89970a2a262c4bec68925e11c5e2b39321095a1c5c35f898105fe0c9473f897c942f070c494928113e528468d184d09413004400583bd0776061c1c58839128e20440ad83010761258e54b8511151915861de83bb030e43fc2b044cd836a06dc2668a09030e258a504c5750a961cc41de83bb1012234c2b089638386239a2b0c3990ac113364b184cc93ef070c4f9c9190a2224524cac9970a2226524edca350a2228c24b1c4e9038607140da89db0aea152c398801100160ef41dd891511ce240c0c38399128e27dc1b1829b101222ec469914512c654f24edc5750a961cc41de83bb26421afc4738903030e48dc9c949c9aa7a137e35f944485370ef41dd818710120a6a0f5d4d708860f5438741b789be06dc4f981eb0386152c399888b13b513360e1891886670edc1de8547099907ae4f981b709be27240da81c3066624640f5813d122907ae3998189122a28244d0888b0a9207ac53d4a09921e2452199c5750e66151c1998997140a26824f9c9f309bd28163bd81e10e0e4f824ffc67509ca036c7d649f78afa061c1de83bb0ebe296440949f382ee275a4f7ce0d08ae1ce402d92e102b20f4c94f454f8aee276223ac1c3120506de26f89c908ea153c0db89eda5022a520dbc177036e275e0e1891c836f275c9408997036e24622a7c9c909be11d42a78aa291170ef41dd81870aee3f4a2a7c177153e275c0da89a688eb1dec23a92890a9e199c53e454f88ea153c4458a748a9f44142a7928890a729c45408a310c1b161c30648418efe1dac524454f8bde23fa23ac46302ee0edc1de83bb22ae163c9bb81e10ef619242ca854f0d7e27bc2658853108211d44f68a8f13ca2a7a4f7ca8113ca2a324f6c4a513da394c54b49ed93ca4a7c53549e58d06135226fc9c912be05dc4b289e50a92151c2a5895312b225ac39a84de93cb23840bb896513ca15d44fb89ee93cb25c44e4928112bd275e2bb89d6939327240bb89650ae627cc4f689f712e227944b5833313f71dac78649f78e660cca4f9c9c913e323844f7c1bd125d) (q (ReplayFast.packedGroup 6 0x734494400f8252040c2a6800f1e1a222a007c227025215dc081854d030a0edc1de83b907760d6c29287e50fb2003c86a83390c1a20fc0e6829b043e24a2306c1a10252040c0c88177075e167c2d081d3022305344da400f825215dc081854d030a0d6c1dd83bd0a4a1f643d287e5044e13a4306883f06c20e2c1d8859f25ea16840d48111101a096400741118b72002c088400f801e002c2db82830f261eda306c1cd0c7d0ce608181290a9a15dc1dd83bd030a0d6c29287d90f4a1f94405822709d216e400586870c360dac80181950c1a05cc1c583b10b3e096419c8111859e0442306c4e9053604a4306851710a62a32306c29b14d6288c3068a508d0f0e0433883e52ab617d43a546418bea0f9230dc129138a145c4dc435b844e0ee4776829b02520d6c1dc8eed076e3b5415284d523220cec1d4861b22921d3c74b90331ce6084c75c463f844e0684081819102ee074c10f829b02520d6e546851707f229aa113c1290d8e089c1ad863f0ef2276a31fc6c7044e0d6c3b5863f0342040c0c88177075e074c77e835b0ed60edc76a83b91dda19046fd800b000e10bc04187ad111e0ee477683b71daa16c42d586271e3610ec3e0894b10491906047899c8c7f1a1c3638129044e0d6c3b58577020615340c283bd077614943d2863f07160ec419586408c7f04a436382270c7d1a1e363822706b61dac08183670c8118fe4ed81cd13e50d6e14d89630251089e36381290aee0a6c081854d030a0ef41dd8db30d0e14943f287d906b6292454b82270b4214540a6811d14d626cc494435b8dae159408181290a9a1dac2c9949706760d6c0ca811d09c613842f885310eca1d9c31f83148d0f1b1c09486870a2a1b143bd8db3053629246fa8381055e2732362c6d709761cd439e85b9076e002c00385ab07721dac2c994971daa3bb46e18f2b067a0cec2f886c522f622c415e87af0ec6020c2428dfa8d0f1b5c14d83b7152e1dac2c994971daa0cf419d85f122f61a1a363c1290536040c2a6888b10421b1c25d81030252153444585770b3621cc42b873d053616e41de85b10b560ee442e950f0dee22cc45486c50dae3c22363c1030252153444583310aee166c43a87d1032a213c43988570e7a0a6c2dc83bd0b620ee4426885d2a1e1bdc45987bd11521b1ca378a8d112a284a363c103025215342dc83b70022001c1de85ab02561b1c265484d853620864fd8a968537208414d81290aea040c2a683bd07761ccc0c28fd3109a073448385171229213614d81bf109a20841de83bb0252040c95488d30a9a1ccc0c285751fa61ba47948759132a0e4c4e9484d87860a6a410c29b025215d4081854d077a0eec95488750b3a1ccc0c2880b119621343ec8db311ce06540cb811d0152208443f874327321afc32482f311e645bc47648f3820604a42ba829b1b6620841cc8787131d2086410829a91cf0a6c6d9810302520ef41dd85752552234c196836706de1d6450086e90dbe1e1c39448e18dbe50ba249c2db12ce124a3e6c77b0e521cb435486cb0ac318a40ef429b91c223f414d88f311cd0a6e09483bd0776040c95488d32a7a153439981850aea3f4c1b0856114121f3414d48f391e60ef41dd812902064aa41c6881306c20ec4194898091fb04a42ba81030a9a0ef41dd92a90e6606147e987dd11a6261c933856109ca512c7948675146a036c0a686e90a9d23ce0948575020615341de83bb25521ccc0c28fd31016232c3ee88d32a7a1ba4479814d02da167c4ca8997126a14544d0898b10fe23de35f933091e70ef41dd812902064aa44698575071a1d6c33a884d0fb2168408e953d0dd20c7c0c1808f020a12743f68885270e1422470c1bd11c20e8c0b28903025215d4081854d077a0eec9548733030a202c465884d0fb2204c4698361071a54f41d885a10dd2408447b946f05b624549d48935124523860de812902060ef41dd92a91026240c1b0838d07620ca447e486d8c621ab2428c6df0f65213608181290a9a06141de83bb0e6615d4292483f820604a42a683bb077a061441c87cf107e040c094854d0f2a243c4f5811d150520fe518946f0d0627aa410c1cd12451b9646487270c5e521401646bd858e3c4a341d3dd1cee1b640ef87070e5114be39a92cd1cee0df436c85290a4e198432a852f062a0d1435e87610d06077a320c1290c822a044fa85150db2503c52a46418252144428b89f928a62972199c129020651bc09387d310a20cca2dac5e1270a1b7c2fc8729281e0c5452d867d0cbe3ed22d9ca8d1546525c26dc9350cc2195423cc7070dfa00b2094c10302ee11e453b81290aa615645438d491535134625694dc825305dc320817709b628ec3728129153e040c0c283bb077a1ccc40588d7248a1ba429287e5107220440c985b3044e27740a68301142a3c8c19589fc88f31b940bb810309b628ec1b08129153e1ccc0c283bd0776155c41c87cf102220fc42688c308f22a6c43f87430a4219244e384d11336064c2d98197032a277405482db1e4a27f2268c1770b6911e6081855702ee0edc1dd877b09a227f473b93750c92271c057847889a3040c2ab81771042271c41188270aca1afc2688a869043040c2ab8177076e0eec057907108f22a1c3248c128dcb05dc0948a9f0afa19062da899a82c71c3c0b145b3820605dc26d8a3b0252) (ReplayFast.packedGroup 6 0x1afc32481fb027a09d440a86e909c64cc48a141cb848e0e641d0915f1022047a081c1cb020508de12383a122424444977893f040a14d200ec43f16560d8c114824727420dfc0c485cb163a4cd40e3813b16a24cac2a593a90e861afc32491b5003a44ba114c237165608a415ec2af15cd08a615e8b530ef60af45a9832f161a08dc5958ab90ce22d042ab822916920cc62b288228453049ca3786530f9e0c94114432f857a2d4c11b81a107e2074a15ecab9046e2cac1b0857d07320cbc5738247057a2c34a56875b0cea0cc489a94650676064c8af881086630e643ee881309ca0ec406d832505460e8458e432f846e0cb61578b2a857b0d842be839906f244d446987dd10261d64a2583b10dd205341948f23163908de55c823704fa2d4a14dc37727e109f61bb93f2846f0e741b7947d15ce089c9f38229a8fe2c72113c5590f9e230c4b38df88397152c1b4839d048e457c46187430c921a3426e4177867e3f520abc557073208a476692f482530cec830410383962d42041c7dd11a63ca4a2586e9029a03fa005c7871fa9001e14d800b000e06f449440818ed614ba007c7cf10e6230c72b93990b39002e9cb8007800e0a6c08181290a9a06141de83bb134e002c0408997132a15cc28a800f102220e439886c51341003e0038103001e261c1b080830bca2602041c0070252002c04089950536246c4d34081800e0202005c0070016265c040c29b2502269a005c103000e003c4c3829b025215342dc800b077a16c41dc85731c2e0cbc439887510ae1f4427b950f0b420c040ab87cb11721bda007c779001d004609586c909ae22ba007c007053620d2003c10302521534003888b0e62003c4918237020604a42a6800711160cc42bb859b10ea1f440ca811d066a552c0a68877106e1cc400783b707720cbc49189b314ca00440408233086d004608181290a9a001c44583310aee166c43a87d1032a047419a930d2a95001e00881290aee040c2a68185077a0eec04181770e620dbc292880b10521f64465887510fe1d0c43c80070ef228c20bbc0830022003c3d081288107020c3988177044d08de0e68a42844f003c54a9281002105de04187310022003c094851502ed020e008800f025215dc081854d030a0ef41dd852510161f94465822701061afc43f8237257e286438286db0d9a1da211bc103030a0eec1de81290a9a15dc40588cb044e020c35f887f0a4a1f94008800f152a08dc2cf814d154908de0078103030a0eec1de81290a9a15dc40588cb044e020c35f887f00221de452142278206061409485770a9a0eec1de85250fb2003c08e839f1506050c5004083820604a42a6857707760ef40c285250fca004439b800f09c6020c196836106ce0dbc4a38a43140205343d98a19257e2a54256858723e2060c9c1850700e209f42fc84848107138c081818507760ef4094854d0aee202c465800f010619246fc822714f60f4c3008a65095a145454a4227820606141dd83bd025215342bb880b119619246fc882910ea1674008800f094a05de4be8a648107040c094854d0aee0eec1de81850a4a1f640cb80a909c60bcc41488750b3a202c46584bb0022003c8b780831bf229ec2528a650b161a24353843b0931020e08181290a9a15dc1dd83bd030a14943ec8197105221d42ce800f08e229ec0038a29039a2432003c103030a0eec1de81290a9a15dc40588cb10fe20a443a859d0a4a1f640cb8471032a1e942dd85b9000e16c42d585b70716124c1d84011801e04a42bb829b020615340c283bd07762a8c398836f073e14944058829023a1f644658875032e21fc3a1859d01524e6435f88790c9229f49198a8c801f089c00784ad0aca1dec008858701064adc0bb874d0da208dc50687130a6d08de48282bd0a0905de2c3833b06821d9c957870c8107161c25685650e6a1d248a386e106760d0438686430ecd00463bd829b001e12ec113873d0b65003e081800f010600441b083388107003c1c583388023003c11381a1020606440bb833306720ebc0e98237011e004404185030e42112a041c129020615340bb81910342003c1998339075e08dc0e9808f010606cc0ca4083825215dc113800f066608dc3e79113128206a2008c1a1020606440bb800f06660ce41d781d3044e13a409485770a9a06141de83bb06b61f3c3e891131072204c0d383b10022020a1adc129020615340bb81910342003c1998339075e08dc0e9808f032a047447d8177020606440d0800f06660ce41d781d3046e023c98684ca846f0d6c11b408386b613a41db8ed30106041c2458e228997003c199835b0342040c0c8817706720ebc0e9822709d204a42bb829b0a9a16e41db800b000e16c42cf89470fba1f440cb848b1da6392c37a817f117641146ec448b815213a4265817f0092023c94c923907ce15a424544cb81060d6e14d81290a2e1dac5464083810608de14d876d14d5020e14d85b90016001c2d883b9081608dc21d8ee91bbe020c90186f4846f0d6c78c82371bed0d6e14d85b90016001c2d886f511761ebc04182331bd9004614d85b90022002c2d8830109f61bd219cc29b10810cce08181290a9a15dc2cd88750fa2065408e800f06721db409481030a9a166c43a884f05360edc1de8a49151a0cbc19984cb140e1afc1be923b0652287219cc29b0ede)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc45ad8b4f036a514456b838b097a2c4c89e86c31186133c8898b23035205b44a044bd82764f7499583f926f61c3c0bf92fa878303340da876f0e9e0e3425e8ad516220d741e083b1064a1b4c59043c18aea20441fc83c0897b1b4cab2840b0e9e12f431c938d105118e65678ac70d8e2b1225ec6e90e16206ca9e88d90f4a12f45888705164112f62ba953d11ae203c2ce88d90f4a234c88b838d0e660d8c9d494d9076220d40c38e910c72202c25e8b0b064a2c6a41acacf227a2b123a7c575159220841cc874f11851dbe066883d107604ec99595650dd211e4a9e824b11a6445c3b7883515a91dbe043813b06fe4ea4a6c86bf0c924c643b78278907b2b2441a86e910774d44a7686e2906b26ac7484829a8961f7488b88f7275101ae1c6836300d520865948b2f227a2c1240dc4910a360e4c58a46e386fe04ec04386e28fcb14a442347bd8c8e00b23dbd1bd028e48a499047b3922e060a3bbc77700511ebe3c8913c8f5b152c2a38b4c8f43521c7fd84488f374a64323478f86fe3b5c02a47898e3a0bba319c38d0c5b0e5c43145e58b9a12d43e1807a835b18b4319802c8357100c383850a822f1bf438e85e48047051c4b08117004505d633288ab0a1212cc29a86e70c521c920b7c4b30a11045e1bf818902de05d40d681ab03ca045c2d680b727891dde2d692248bcb17944b4476f816e245c35981828ed30fe49bd4765a226233ca258f29029a1ba43b2850a887308cc21c47678c524eda3b2cf81137d1d3e46784748e8b05b47914713880a142a386c6b314791c161ae94c08def159c09e8147033e02dc3598023895a008c03d46b382d61aca37ac5170f3d1b8e0cf861b816e186a370ca1f0c3644ba369c3f9013d04b68e38a1f0c3604b2368c2c5053917ee29a88970c5e17ea364cd6d1ace44f468d46c7864a1b0c17f46c583fa517235bc4ad0ac639fa35ac4a523151ace0b08028814b02940b592fa8d0f1c0c490850a8ce30ab457745c38b8638b2337d4131f09008601084088cbb1dec1c086691312209a299c68926524764729853306761bec18a81df29ed166631486a288ef152428b83c90b32228c23b4643855632ca31fc3151b2d18ae3bd86708c37031c014460d82b617e617a80128bcb19bc32e802c8b7b0d8ca3289c089bb177c26e45bb86ce065a2dcc649269516de3b8940e89bb1374906448b8ff2122a2d9c54b0b3a216c29045b18fa2443a2d5c6bf1e6514be1bc818b057e05941d1945b2676238c43845258cf6226c24945058d9222b41de44fb8e7245c227bc38d0716312a26ec8930925001e00388f0860b001c18244d7800e2222269c0070f35004e00380128997001c3c44493800e20ea245c00710d110ee0038880886f001c2de43bd800e20f21ddc0070f1d0ee61b9800a876f15443618744873f1b3c36e870e86b71adc97184b881a71fb425885d68007000c06991c323dd0d064398875119e445c3ad87430cea2552114c77104510ce615f8f04866b19ac8c7431b83d237a215ec53513310a064b3874483971f743ef87f3100a0a02081d003024e0acc0f4832728cd0076081801d272e2b42081c103003a2b445aa857503822d42081c10316a200740e08ad080d7152c174806b0ea9040e081801d036a2b42081c1cb0ef6040a151c6690b1a1cd40c5912b0ad2526c22b93bd0d6617d426980cb0e1e225c90f83fb20bd072e1518ae7003a2b449d18afb066a072a151c33916a5040e00e8ad106820af40818b530ce20e0400e8ad1031619a4413835b15f6091c1d3831b225e0a742fb804d236e1ad428082a286b7040c5a982bd104615945a486690ce22d0455c839706b6129459b839f161a51bc3e788cf0eb619d4a0d439f904e19a437186d30e1e225c31586a286b7040c5a982bd104615945a4866903622ae42ce88750fa251bc73b8b0c82070074568834115720af40d883351656040c2ce82ad10ea21f457d87d1222e1e9489a93e510fe064c1bc82db1619040e19a8b2b1572040c5a084a5166e08d446992450dd20efa081c33516560e3415e8ab906de040c46794b90eb50af619a82bd16550d067358b54867300745688ab909462d049a48afb066a0aac5954335803a06fc56843338c6a220a18cc7770453476434486fb1ca614d444b862f0d4500761148771003908a600e822906310cbe29a912e845308a40e5432d8ef2074a18cd14b15f50c3ea5394d084531de400e41f187321ccc0c39113119e50ac40341038f9e21cc46189a31cae37e443f8b510152192443c8297169100765aa801d15f626343e7810315ce0aac595822916a637145a0900303e1040e0818b2b003a0ab457d410382062c3400e8afb16aa26343e7830f16a619a43c1881b2512159455c946f16910c3e00e8afb16aa263446187cf03e20dcc72b8df90152192413c87871f85040e00e8afb16aa26343e7810315ce0aac595822916a637145a0900326f22ae2114c22703e1040e9ba810316a507c60e28ab88207007457d8103157207140e5c2ad1655040e1bc801d15f62d544c688c30f9e395c9f28df910fe02a408e86490d7e09e41a682ee803b2d5400e8103105a08a200ecb55003a040e5738229038a0cb2075c1f120ce0c3a00ecb5316aa0074586836904520dfc12380eb168215540818b2b03962c7499a8325227a1d043a183191692) (ReplayFast.packedGroup 6 0x2c0458986c51645086e43a8175a22e16c2004c00910ae0d42004c8570012008c42b83731faa081c0118373076a0d1c0e28585109a1b8c4b78fbf02ea05fc423908104363d42423c231108d226ea3d820687db01241f648939fe208847ef45b1a42e16c2107d149041d222e39d9438911351bc55f447382d60452020c473008122062818182863f081418f42bd858e081415e48778e6a15947d24719a7d6374c225411b869a046c2d6431f8e320c7a036c06d00e2481a0c7c585031d1c460c1811503c518561a6824b063a1c44016407f880201fa0b8c61b033605c430a4871a91209e2431c8630e5d21a69fc95632431218e221885b0895217623c88c90e5120ee29e883a90b70124a9f42238446216c110822d2069216e47c906e90af1e1c01146bb8a7a1aea429c7dd22260a4e3e8911710e60a4a067c397019d21362c2863507f21aac35694d70d0a14d2067c0cf1e6113be46884ee908f08647a24841a38a01ce03987128d7714ec35d83588a7f14fc9e5805a907f00a430d80a6907b152c2a48cfc907712cc35d933b005920de23c94f3267520d61b48367177520a621984271ea9205631a94aa879f0dbc1e744f5922e550a1e7c8d3079e235a242c4430092112a1f1c6ab0d5218a429a4351a65a4f741a88707112d0d46394872d0dba18a444b41ef870e0e2457841e583fa208a035d1eb03c9008e03585910046074c1a88485010e059c38393dd102a17ec0f786dd07c64f4430b448586a21644011806b03a6059c04387e50a1619ac8ba8405019613d21a8c5910046074c1a8848490472c5c2528b1880ab0f942fa805490370fe497d48158356225a242c06b0b22008c0e9816709091ef635086290f7912169ee81ab112e17ec36e862f00aa273c397435180d6062c2568379028617840b394eb23ba4cac4d2818306a21212405cc21180651bc5b247db8a9615345dd47b78a4e23aa3d3c54d0a8e2ed23cdc3e1019612223c7cd771a4a51bc5de4777a8ca21d23a8c33d278d0c463348c1280d701ac0be84ad0622008c8b991dd0deb1bf44ba889680d7008c2c8806b03a500262c2882314c6209c29486cb0012225a035c3112502008c3bb806b03d61b8c37b87510cea1bd42ba8bcd071a1d6c3aa8517156e2c2ca568b4c8ea319ac2c2920f0cbe1a8c07c862f08f21d423bbc6690b33298c41386cb112e1c3c2cc406b82ce1e3c011816703564a04371806b0c5e00d43bb478f87f228f4a20937b096a02342e6431180460c448b9476f96122c1c56286c7894a13448ae462d90ea21f43d285bc8857006c2c283f90c6a0294a6b844307b21c3a188c6c7095a4acc00d9281004647743748311160a2cc45798b150aea18b4159832711a90c4618884390ede15d492288d90f4a0ec40c9842a8edf2c4c5808b2303fa2052363c0230b221b1c0e946f5960a2ca455894b1165d07ae2c283f90c6a07ac3d546c78ef6008c5e6928102ce273c36386f5080a1d44374870b0dc61bdc2ba881b0a2e2ca455b8b0b169a0e34a5692448ea319ac0b391c70fca13d406591748deb19ac2c291d100f603e407984b50ede00a2363c78f02ce273c3bd9281004601ae37186f700d62c1459486f5165d01ae2ba86e3179a1b1c2cd88750fa201ac3a846c78d8e145c25285e316991bde37b8b4e8f1f059c0d587210c5e1dde8ee84b3112d1dbe065895683cb0fe42c289cf03ca03cca694767a226233c270c4e526ba499a02cc56508ba117c02c81e309c11d4655e8b4d28de2c423a7cab3166a51bc58346f7957e2c4ca588b5a8dc72acc59a8b070c7352c459d44f58b9a13d22cbc33b1ff111260c6942287bb0f74224451f87021b543a844f58eee02ec014413986fe00a430d813889cf0dfc30d85ad027304e40cf443986560ca45814023a502008a1e0c703238e0dfc9a891e709ea0b9e30d82e686ab15dc3d342e78a52539a08bc16b02c2186c1aa40a587f20292011c82d004503d62b68707022e2402011c0cd07820b9c0118b47167a12943db8b1316b62d3c28b81b528a2165a011c2e70782033401181b50f6e15d4ab280f5169a2d1456a8b1116760d7435a8873097a2634590947f15fd03d61bf84390e1605b404f8d150fca01f48e3861b033e04e42d6802924ca03d4a3d44398c7210e436386e306c615d499a84bd0b3a129459a913d160d12f61c68873266621f221cc363071a15d476080c1097a2c6c3cf8b02804715d417383c1019a55942c88b2f164a2c145938369094a167443a911710421d0425686bf09ce0b9c2ba80cd2aca2c9c1e08b25094a167443a911700462082173c3c1019a05241738b3116b62d1c5a78b3d06c60f2428b84a50a3e21dc43e88370f4a06d456b89c1046210e2173c2e70312172ca3d42e7819a0f040a4878f036a15d41738b4d168a2b5459d8b210792145c35a90a7097b383c43942e7819a55941e08149036a12f43c793dd06c60b9c26786c70dee2c5c99a85fb27261c1c3b346f7894a178c31485fa8dc72c6c28b8b168d8f2cfc28b8b32899f2b2c28b8ace85cf0d8c09d932b071a4f741bf8ec10a361d5417488750dd219d4324911705ce4e4c35f91b50e560d3413c8629016e00b4359879a897b06d41e080cd029255945948ac9164a2c9c1cc8517094a1f6c248814d0dd204ec28587e5030601c437143c186fe1bdc06695650782)) (q (ReplayFast.packedGroup 6 0x19d49b5426786ca08f445c88c10fba0a2c527423b834230e46d28a731a9908460de82110ef6199c30881cd04760aa4672423b858a447a108c365039a08ec1088d731ad634fc15981c3177251844ce42118476084439981a1120235346cf83250566070c4778bc684771dec0e681c3055e35cc6b58bb904ee41c43ea87f503d20aa467283a104761924714423b86ca08ec13342118ef6073439285690e2a199c3a486bf0ec6236c5eb82111b011d8e0e68895055e3602392c5330d3307346c081a11b590b1687191d281af282c06b81e326b504c6162813124411a5e73181088cb70aac67d46118ef615a4333866d0d2e1d22306c2ad18c117261cc81550de646eca1a430d82aa0c3495f45c384b207c22ccc2b11f0d121e1f084868b271dac33685930dae525c19e833b22f6196c18a802d0ec618443924383821a0494182435f8afa527a184c1210c190b7e2c580ef0d3101361c1856d24ba013214fc77b0b3108466ab8a6d1b6d06864cd85c30ef608440d0835f18e506860d0877b132e1b6473b85c90cc20d141a682c303be14049ff829e83430b7c9b381a1061202bc0ab877b06be345a184cd350fe21a0c6de42df83861dec1af8ba28423170c4cd89a3055e264463f832505664d9c65b835d0ef6123465782631952049c536946f0d7e1f3c3e9911310021ffca2584e505be053406d821106121ba428587e50e4a3e043a4869b0541268e0e189a092330abc65b4031923238b493a85270061170e4cd85c3037a0e840e1877b133226844d28d3518e6303405789a312a926960e1877b120a26840de83a10b860abc65b8be9195251bc4d1c7cf2226512c272814d01b625fca6281df1c5126861578b84890312041d8499b855a266a4ced071024e1f4c3ff81e905bd266e1578c6093331dec4a44997837a30324cac77b120b304c4828fd6932306f45f445378eda162c8ec87ed2402127430f8536931f03a4014498b865230624c4c0850051261e07494da869704bc09f8028836705340d9424984924932152c2a50e0613541a5833b0e4a1a6c3a547f1989e355c65b9507200509de64680af177104ae13b812a83bb076c0ee880680271fc4009498187923e5a4bec0ef23ed25ee314853510e125c63458e2d0e02371a4b5c23d11a123de2be81870e6623dc81b4947928e4afa11bc379046d199631786650d59207e1b7881e87c71c3c1f14969931a1f3a4b2c1551e59258e801947f0f9d25863798a728ebb0a2c3ae484d909a1f721afc9830a4e14ac92a426d86be09b24afcdd312b3036c9e045c38eda170a4abc17511a510ee2ec843a8d1f0c9434749558aae4bd2078c01701e1254e86c90f308523d9a368c24707421b424a7c51327f5135e08684d68b7b0e34a5692670b7a1f749ed480d8a9653623cccb930d4b0aac5bf461d8e660e5c537880d0dd61bbc1de46098f32182430e878c8bd30dcc9d545c392321a2c93a85c30a4e19842f486a492930df436c8e77057e50724a3c7e311ae50d2426c7d1222e21324a1c7710d164c9c9a14941956e400c572493d97da0aac600492f8d7e4ea2496d37915fd24a61a6833f05dd0ef63f883bc92471dec3ca492195be400c558491d90e621d446791171df22b742908b20922b148455e490f8de61242486c4a51abd241e77c8b62920b198432a828c84b7089c1b1933503e2096c6fc49038b9600fe1ab803e92030e1c1c58c1491ff0d7c1b08b7e91fb1dfc4c141778f0e0e74941817711d523e63e8846091cf03f447348f7895220e2479c35f06ba2b6a464c17d119123c69a38b2e86a30d445de48ed81de4d5211dc23b250523ae07788e78d1a49a246acc9b01de1a349aa400f86de152400748d186da19443989003015e1f3c3ea93d5100e1fd484f48bb8faa4f543fa86bf04ce079c7d9484d86de3cb472b811d01520bbca5d82788bf7129459d4055909a4f7402a83e30d0a17ea45cc3970e665402459c70b078522c6996870e915f0fe428748ad8cca4b9a144c28b05123ee230ec61d262922a63c183770db239dc9ba8909068a5072287c8cf222616144db944b1e5214e4287483f957e02bc576402387f2008a2d6c5ad107d1a3e1c8868e8e7f15cc39f48a3887a26a219ac78706691a0e3bd868290d3144452548578f0a503a2dac7710b69211e39c897a8cbb4dd432e45338eda14ca41bc009003920d621e899c8f7f1dc44f246bd8dfe1af22e3c3a10b8d1dbe1b08bc08e7f151c51246e38716297a1e8c36f07a1048e1c3812281e30e9c078403f86f200fa1a5c76b06951b1e3f690368d8b1a1438384030e7d16c61c4838d071630022cac389071a2c0226dc00915c5127e4c6887288f315341b080c088c3234c3ee8f2924ce512c27286e90cea113e0a68594885712b42c283f90c6a477ca6b844307b211e4387910886a3400c648434b8daa23fa1a4c70b106d0b2e6a0852118f109de3df8012826b02f413b9143026909a61348bba84c7136c6094251889e127a0fcd3dd0dba00b2028c46104a101360fc8051009a098a107d551106a475a035c253032d008e31a806b26f50026011837300120e7442b83b483cb0b2ca1340cfa292083c03d400980460dcc0df8787001207141da834706920d2c706834529d60ee4434889b0856087ca2881b106a21dbc0678ac315ea1b1c57b40cf819e208c0f2945c86a3) (q (ReplayFast.packedGroup 6 0x2bcc0e1947b171e3334419851719ba23060478635089645249f548338aee152c174859b10e621d40f887d104ba395a3f8c0352a262fca1dfc5b5077e1fc41b1857710661dc426a860911823404669815506521b8a304c7710c1123061c5854b11821444434954b10ea05543e8911718aa20344b381c3171923062bb8cd5038622565cb884787a2048a419c3bf0fe2152c3b884d5003a20cc2888af890670e2caa5814d02aa1e3457847f18fe216d467047f18ee21354671886910e6444c95f860919990efe5f99521077e16d45fc43bf97b6152c3b884d517f621a443a87d1222e20340e1896716bd055e419815726ea339c0e18b9b0a9a00d45ff838b13be0de41df8d110fe21b7c73388c08fe334440e18b9b0a9a277c68288db28f634243dfc869070715341c5857710e621d488987d1070519f61eb8028877f070c5cd854d006a2ffc2da8771077e13543f843838b3e06a41c185a082af174c0ab44d58f7e38e426a867d03f1055e01a8847112a055c67382af18c5236e1c589df1183336406c88110652467a1c1c38325e9055e36c837d0aee5064341877b13320204a078e770c924a1c0ab88ad11824ee43428c552aba3342460cc651a0e33fc67a88b5815e11de2528476915b2e749dc8b8c82af33e46858b9718be33540578156912b2ffc5af86d906fa2f6ca0c8683133202045fb8bfb1802400c3e88684908f070c41947f18fe23422419c0350b2224b40e943bf9a0a145cab88cf30e060efa415c36d0aee061c2a587310b3621d43e891171e0a065c3a182b1057e097457883910fe520a601a9172900312945fa47f586f215dc26bc54b0436166a0a7c05f09ae065206cc5772226383c2cf81a91032194c0a780d88fe30e2caa58155273a3362095c03902551eae2a6854717290c261b581730156065401c83088bcb0d1489c45b9a6ea266206cc039060900d60de803501b206fc57945698ad223f201ac1bd006a03640df8b04899b069443f8b7682c721d44344035a72e00d20aece571bf202a42dc4035837a06fc06c8b3101b21fc42a68035001214bc00e815d1652133458a415d86f2050c0ae86df29d64cac98c83450586058a266c6f30a2229ba01ac39701b22b7c01a877b165e133400e810f0a22174c59444cd8ef62cbc2a6818b02ce008c02d8b2509462c9c4f78b290a2e12443fa8754806b2b7c0c8803506fa1b649b187951cee260ca0780d5164e2ca48b48b25015e260201acadf165e00d42518b26806b00d400e85e50a22145459484cd1649179601a810f003900d60b393dd0d0606ac597932d005a128c387873b164e17943d581590fca2c9401a86a28feb1ba433a87e50bc91fc60df81b515610b2e1658d3a8fcf1734a02461d831627ba26ec5750a9a166c43a91170eaa1ccc0c2836f05d21d0423f84dc821f0e5c399823d06d615340c28e170eaa29bc174887310ea21f433b86f30c9e201c3e8847f0c3a043c0ca476b9c1a0f7c29f40d9837a03623a4c0c50cd6563c031468591a621d477c901f19a519c61bc876287bf1a1422b88470e1e05641ef940a8a1b03143358489115a1434084424b818a0de48d288ad069a092c338867512ae1fa2338c0c50cd6122403193df116a18a43908723125600b22cac043239507be43a824481b303640f793750ce107be06c873d0b2a2bbc496899901021dec34181b103de2bc45808795003a1bcc57c85110921165606c8749036a06c436c899901024e443bd8683281e00741c483af0556173ca958add2afa1bcc3f340d9855a2bbc2ca852f036a0de441b8aff15562bc406c876b16011f561bc817511a621d477c8245199d1dae4ab8ef88b2b4e5c56c8aff1602165400e876b2a7a3be4374883315e11dae4678227036a2aaa2cacb010aea165456c8167036a2aac251822715ee233c3ad953d0cea1ba48ee87e50a7617923b1c6df29d6399c394872f058618a438d40d981b21dc4996474985562b6a392cb4f1df22c6a2f2d3dd02ce062c0d5940502b2238c2f294a122e91bc62b489828a4b15d41c383630a96473ca3582ff287a177c4088637119e54f435786f10a491b2e062866b129a018a34cc18707221cc495f87dd0fa21fcc12c8e56891f0acc1c794d1091d19b62be8733072a08f41b290030f9e444c467880728961394158814d063a1ba43ae46198ee21a2c355460d8ab21cc4113803b294a20622eac15f105517261d0906084df14dc13743158ee225e418a91d88a6f14dc41489528a6f1084216842f1eb10e4e7b392fd08363d72137c26f1ec90d0e124802885f7186401641a183420a7e334829e8543021c150808500b90a8605980870d66081c4c3805c800f001c7e54211818a45d20d0c211272206f4392821113321dec0e682a107261b64a07868306fa37d40d08c391b3e36941628d888343084439289990ef6073415083930db2503c341837d1bea06846128d791ae63584162c1550de6253a150cd3f03423532018c0310c420a8213bc6890a6d099e46987dd0ba908ee34682fa842307341088c8d04761844306423b839a084464681a119410846108823b017f199c3bd85690e921b2c6a4866d29363e1438780bf06861a8a11dc1cd1a4206846964211837a084449a86e91a92249c34c877b1bea0cfc19d890504c6070c0e694f1047630946bc8d3f0566099c67294610b92) (ReplayFast.packedGroup 6 0xaea199c08f005e503a149c77108ae2094344858b23b2394c07484990df60ccc14942bba72235ec1ca85770bc22edc15d839f11a61f740d480db104a3a142708d7c873f1f4488b8e57282a37e215dc5e1176e4e446bd8a33003a0e542bb8d71079e0ae40d481a701b6037c4128d7d24ce1d6433a86e9093a143464581570a2e357c31a808f1181055e2bb836f0a96166c419815710e90ae61b7885285270564351401184960ab49c8824b0bfa0e540c384770fb64a040f5844f0cfa0e7ca3d82931aea35dc6448bb51a7a1cc4230823d06da1f4488b87f3032a065c43f8df905760ae401c85df00210a4e2bb85171762358c6b28c851a720dbc230823d03e20a4a1cfc0870b0a4a041ca85772592166c06d88731f5a08648e89113119e0e7c017869f080a13843958b310e16470401b89e30985113e2c293dd089e1dac0be80090a8111de0c4837b0ad616140f5845700b6150c224813b08ee067c27e864a8bfb092c01a85fd0d6e1c622a0c1590a811c6601a81eb0cfa555a342cbe50a2e2f8a33ec749106d192e064952723a118aeabd848889ab1dc426a45fd855a308a2f4c54b0a9a2dc22f2c54d0a8e2daa2f0c1c30039174618090a689af0f9452d4477810e0dec2b5929b0276067c05c80c90d661c4a22fc54b0a8e310a227c8e10ee506ce46188cb22261e8c0d381b327c9107e2bb954b2592166c227887487cb12b42c283f9011e11141ed870d08be039c24d435787f2023c530844501d2039c33e42ff93de0d5c0c7424b806a048c5f7824b07ca32f417f85e90772332c9dc8cba85ff048c1f28cbd05fe092a1f2c03502462fbc2bb89d107160f9420f81c3171615341b084771992135c660800f2226233c2cf92bf035232ec3df8cc3029e246c3e88ccb10ea3ca427888f489af048c20f86cb049511de091841f03862e2c1f2824b13a200d45f783110f7e330a20fc12315dd0f9601a812317de092c2bb8cc5106e070c5c583e519921b2c660800f2226167c0a6841f006a048c5f7857707160f94664824b106e070c5c58cc50d96330400791130352036c2cf814d13a2510465f83830d69113e3e8814e87cb048c125877b062219a43158a631986463c6608cbf07ca3e8a125c123049632f40e68aee883f330c55284d119950c2604787688497048c1578c5282af1f441844123806a048c1b8824b02ae1e1c0e693750772299c0048837038a0d141a383852b1a1d8c3d5841f089e11dc4568b5e88ef05d4342444f9802336c5ce92bf02aa213220fcbff1a223364ab88d050de62312041c33901050efe15f94ea85ff073441b4157839a055c57c82c586e21794a754157839a2b640ab82c505fe15dc0e68371077e0e6441583cf0eb2145c37483c315e90efe0e68b0085ff07140e68aaa858b0734561415785fe07340ab8afe84334f744588fac82af055c0e685d10db215a43248f33043215dc56c8af7116a2bd20abc1c517361e1c42586d90d0625245ce81571e662e5c5c68399058a2e4217fcbff17b6300442585d10db236cc2b4857516be19245fc8bf7015e11dc7998bf4849707b4091421995fe36cc57c41ed8eea107a0abcb9b1b662e52091c03502ae0efc1bc8879089e16c417f821909ae070c09181ed04960afca758d07172a34043fa817511a61f74794850589e2167a125c37919b62e346698cd502ea1b7c3ea88d3271e4cc20f6c57728f607b466d8cd304963a14256889519a1048e01a8157077e21e422785b105fe135c0e1821905ee048c45681ed172d048e1bc81751026048a0f6c1c3172a192c0a193850bc21adc205932b03da0fa226bc21906f2135c57882bf29d62be226bc83727722c0210cc5770a96135c0e185050bfa1fd41e885110a2e1d7c10c947b19de191e04782318c6a1c6210cc4d703861fc46678219046208cc44d808f0c6a3d022fecb9d171a51ec5cb851110d24a5c3aa887301b619d4a0385c48a0b135c0e183630a960bdc2828b9d097a192c28b8ec08a0b15dc42344d7906e135c2888869057e1fd443a911727521afc8da8aaa85ff21e401a8157077e113c2d8836306f2152c4bb8c010aea236c5fc81430dbe53ac179932b1cce0d341618bf12a3a473c17f83cb287a192431b85df102219d432388cf005a54f42fe86ed0a09236e2ba83632a4a070c5af848b07a214441e58bfb28f65472227c37917e64a34674844f19c23a1436f8e67250e052435b84ad171e337c44ad037001d113e1bc8af303862e3c2278ccd067221d4434947b19c5113e6748af303862e3c1e792670cea3ca4374837905ee4a1c0ba87dd2896113c272487984520efa3f8c7f1171a335428887f48fe30e2c2bb854b112a1444aa744d7906e0e2c2a585112a960554578448b86f2135a1dfc5d30fe2055c01a83bf091615dca85887911b631746838d012772334c15f81c3172a089c88988cf20c2167c794833b09e20ce44d748db87160d8c2bb81870a961cc41578c5f18ca144425592972a960ba428d87551fa6017c31b86ef0132038a460c02f0e5921e60e1947b10f231746838b9504b6334a43cc3630aee0abc6328c5516ea12f499a83d1233e4ea470787cf10f1192e4608b90891733a424585d319c1122e1cc873d2a1a315c4ea8577030e152c39888db19c6144443484ab05d21244964887310721944327864b0dd61bbc04c848a91b7)))) (q (q (ReplayFast.packedGroup 6 0xea43b8925712e107e65e680e1049a0abc0e685770b3621d43e8817320060dac43981f91b0651fc2e18d4083f3073416f8d6c82b34f7438190650d2a1a4442a81f928861caa07bc875222e0db43a187d112cd038603c80e101ee2dac55385110a2e2db41848b6681ef038403c80f715aa310c288851718920c2461940f781c201e425180f7159e30dc0e68c2106962514622838d044e233c3ad87590cea056461685150b4a30fa1d3c6a10e460aea0acc6e9188a023c31a933126f61a9c22c86cf02b2305c1ff86f3187d0d2e1d4868b0ee2116a07bc5110a2e03dc0e6834b069e0abc60e434f839a023c184958d1896308c27b83cf0eb619d401793e886971a2c3b8886727d230ba07bc511099e007421f80f70cfa2b24a288847158d0386070834b087e0abc5da434b81c2144428b82af06950aee3178629074e140415d434b887e2ac407fcbb706122ec2070c577179a01e41b592dd087e03841a58d751b722d3407f834f1b2219f46a984bd0b3a12946d0868d0b4b115c4be40ff9b7210fc6ba85a501fe258c39a8da0869701e496e80e10a22145c12682af069516961c5836b011e23ec31585a511d61cd44b18da68e6b116424945a5811e18d4225844d010e19f4200874520663e042d2462b9b7e19f41948d58869710fc6bd83091ac5038621f8bcd01c20d2c15784a3087e0b341b585771aee28b46b3839900c21ba42e48d5d0a2a35c439a87dd0fa2445c0b9957310fe37e4054811d0d7e19243154735a896139447c814e8b93023c99881b3248d01868f08e9100c23ca21a5cb29169e089c12d85c91635038625185770a22145c1e782b90e6a0abc21f80e11abe35946ad89ff24cd038621f8635011e112c0708d7d1ad2512c4df80a7029a01f41a5818281c3023c31a844b087e021c33e84010e8a35bca2589bf029a03823a2c0a7255a00a239ac43f22e5126e2c2846109360fe46b2471b873211d238ccd690a22359a376c5df08a91ade346845701b647dc00e46a5a57e00722e4c2bf0b9119f6385874481ef4f7438180f720c9093621f824c81ef03dc42a464b855e2ac2287ce1710d22e0222ec54b0a9a2e1a12fc87f034a2d72126c07922e506be3b2887281fb055437140e19f02143c8ff4079836a4c449c580e1125201e2070c0e11d9205fc017938b268203f42c893490ba615bc36e86cf124a14040d7845d005a18a4396861f09390516861906b045a084c87e825f2131038639a837d11ce0afc0b2924b028a47241268205069603822fecd6f1df234ea2f0c941167d17461a88d6e8b8f248459344938c6a1cac2d191fc88ab061c2cd8873222621d41cc875509221394a25847f0c6e181c37584f309263f4c04c845488b74c0402a43bd8c0e445c43f86af222e1cc41b78df910fe11fc40385df0c6e0ef2041c371010503965e793b91751029e12680e508b602d405345419f023872287c6210a1513f622b92e088b3171c36e86cf114a21ec0ac850108b1136ea348874894310648764487a3f222921d3c34d067e55d498142ef86d615340ca41af831606ba070c3a7031647e407082ee852317042df871a82eb158c22b80e901ce00dc243802881ff36e49dc8d52814b1cdc2c584a080c3500c0a7401180c200440e6801c80c3004405281cd006a092c0ba8683038a1de400483950aee01845758aa915da0dbc0079113119e06a40d38f290fd20a440a686e903e2136a030c779072a15dc27e850d2226233c28781a9034e3ca43f480db029a1ba433a80ff22921e1c030450d8f9e230c801891489fb2afc2518b5a89b703fc56e4219a27e400a0bac1cd0d0600240e28aa71582128c56a4157a22e1182052c011039a092c10c8011006a0b143bc81750d0607141ca857727ba1e1c9968b47156a2d1426d890b167e161438782b9014a06a40d38b3301be145c0ab44d78e1e0152264c4570b0a41747188403068705648ba4219802200d410c42bb88b200b210cc1cd04310a86045898884332b340bac009038a1e1c99686b727ba16140f582190e1e558ca06905d243e100c0ac848880ab1aa4355862902b1004601a824b002201541568c231ad215dc1508d7b0a9200742f08bb70946322c1bc817510ea167425286471abd0a861be86d926ea1dec9bc87950e96503c6458bb71ae2192445a8d5e80ab00441258035055a135494682a10d060aec1a1844f0992135ca3d808700a9132694684998b0a152423b84610fa2445c13482532006065c6478df9001e11ac47b44779b062ef42518c9086870e5426a86830386052400488f116622ca446188cb119e203c23a86b516490aee0438ac928f6135c154805517c10a8626484d50d06021c27e82bb08ee51ec26b849900ab0154017808b010a0a841a144999792130c352849912d211842d091170a1a4e4c2638c9d04b6352a286c2ab19450aee0e182bb2a6d13f626a8c3d0aea1a0c61d84c9071213f45b48acd28f6135c60a8c37079e11d43f48759055630ac33c86770dda145c26e44fd83860aeca9044c989aa1a0c60f95331ada4a346b78395164e070ca3d8bb31a760dbc23087d1222e065443f811d0d7e0bc426b8d6720660f3c15c84c709921d642e881a689870e5413584998556329223bc2ab09b5113e0048ab1165e128c56f441f86de107a15dc1c3106d086e1bc821a8023092c2fe8011055a) (ReplayFast.packedGroup 6 0xb140e68b4f27722c6a094c08100f20b340018123072a0044aa58155039a2c84557810f1645020600180810c1201e4166800302460e54008857309d204a428a851104a255442e9834f192a32ac5728b8113860ea40304251859a000c00881290a221454040825100f2048c1ca8573006a164464789b116f63244642836f00c20ea40e941298102094403c82cd0006048c00885730b360ab443a8873057e323c5bd8c9102520ce2128c2bf00f20b34001801109d20dc4a7582510a1e21a41a78cab01062e02128c39b06e20afc439887520c232e419c8b88810301e4166800302460e54008857309d202042da87710ef2094428a8511069632546558b812aa2503c0d7892e84a30e540c385732592552c06d8155190231f439884ab0b161a241288fd283b70e542b04081859a000c00884e90246020414885d3072a13a41be848504d6320a040c2cd0006048c1ca801109d20b140e684c080f30b340018011006a048c2c88081027607140e194250f5201e40ed85470577170c57241db8bfa144434a837c810302042a280e58ef6260a040c8a9059a000c0918395002213a434889230102076c9c889990dd21374072851127f60aec0aa8ba689bb13a426e901f0d29137615584dc8d2b0aac07bc0f71a791a4636c82cd0006004434885150a22248c3bd940f19290df6274837d069d1a46166800302460e54008954b02aa02040ed89990dd229bc64145a58ae6166c43a87d1072a552c0aa8b192006169231bc1c315d60aac597462b85561172095c253029e55cc0b98a3f025517f61ca954b02aa2c541558adc8bbf0b3400180352a41170e1558b288b4b0e54aa58155155d15c637580128ac3552c0aa8adc80f3163c03c4525873e21d226ec87310ea233c3e8900308b717f46b441af9186232c88987a3035d0e9e2a5838b0aee089c0a78a0e835f069c0a7d1130e62061c0d481dd029d05666bd81551a81000e2e9800281c34ee45d640799b66074a001c0e1038601e40018159075e559a0acc079000603840e28ac8800703840e1800282971dc493a400381c24de43d692dd0296038424393790006007409d837b02b206bc94d9437068a0d341d385770b3621cc8af8b22829703840e284870006007496e814a835f06bc1d3c511163506be2bb859b16322474591415987164ee40aa954b0a222d3a0a5cb1501ef0e449dc8155029635da001c0f7055e03dc070813b06f61a0c0e284dd02b22ca428b8b250c6a1a342c281eb07f2000cac34159827605649ee81c5090e1a0c2bb859b10e621d488b8b2f162a2cc447881a50722383c2488b270d7e430c37483a70e5503de0708561035e007424380f725ba0e2c22d84c195ba12169dc8155069e552a07bc1af0ac2116c96e80f6835f03842438add01c204ec2b0845b010e121c0e2815915be0dec260857704fe52bc0d7859d0a4a55f42b886350bae0fe42424525994626f419485248ae315dc2ce88592af915869bc80e0890f04ec1bd8189057e0e84243923a81ef038400e81c519220d2c1cc84912772552c37480f718f113760e28e9a89834a6c2b59437033e0d141a680b901921acc9fb818288b7152c2a38caa86fb14449dc8c7c869f32b42888cb2869732242888c8a852350c464840e181c20df414842bb8aee166c28d887317a622445d742918db21a0c4cc877b0102076c3a582910caa1cbc35c941c80631a2c3b680311b2d076e1be877b0db21d34294874b0e4e4c142b040d98a9a0e2c06c81db03e103de0a68f2281c301e45e680e101ee2fac5f28b5d158207345f092dd17da15d41c683cf0eb6491430382bb0a220d3c34242bb8aea2d741e7875b06de166c17488750c6e1f4488b8195032e097c26086c1255211ac26e40f781c22f341a580f715522e045c481cd16f6554415d8ec110d2145c1e8cb8306122df215dc873097a51fc5bc40f7869603dc2bb80e1179a09fc166836f08b60e2c126857107a2270c65680610dd2172464a8515194e19f49ee8c7d097a4cd42ce87410e86129435f8649193a0aec39543d18ae20b3413f8bcd01c203dc1a5845b049a0e2c2bb83cf05720f4428885170b3e55b40a685a51e521ba41808f230b9231ea2d2c8d5196515c6166827f179a038407b834b08b609342bb8ae515da0f3c15c83d10a223ca42cf956d003a0c0433e8adc88b715dc22d81cd192232241cc83cf05723ca44df944b0dd205347918c79257e322c28592990b924e1c92a445b887e2b7a22ccf2907531ba42e4434b87521dc47169301265a1c0443d834a87070dbc3e89117274e0652126c38b06de1cc42bb81870b364a5caa588750fa211fc1c1814e83f32b9456f8511043e007207bc0e1179a2e1c5758cab039a323c12992dd197203dc288851719620c2464c40f78aee166c43984bd28fe3202070c07903f2038455381cd055e2d92070c1f901c22f3403c84590946093496e80f71d8230f447a857108ae495222cc1f900f22b540e682af184d07e60708bcd0aee166c43a911703f21164398836d034a1d0c29085df08b6073415786490aee166c4399113176613dc5de83990eaa139422a867501b63eb45db44f78d161dc4354445b83f210fc3254459957a07341578bba83f303845e685770b3621d488b87d106d607e44b38742802715dc2cd887510e6061caa592c908fe201c02f80128697)) (q (ReplayFast.packedGroup 6 0x6f456d8adf021e0a6456e408d837e0aec1428257037a050404d82dd094a128c80187cf119e3be417281650746516c09880f301f2185c0f18183011a0abc59242e5962a24ec59042dd837a000c5848b27021e2c649889536857706f40a0828500062d1c58981bf05632cc480182ab0fa22c0440993110e0a2c8a142c1bf05090a660b2945b026203cc07c81e309e90a160de814104ae2afc04d8ab5156212945598299050a2af214cc5211186233c77c8aaf26225602142c6350ef6526212bc1bf050a095c0de8aed0ae606f404d800315b60d9c2a68adf20e61674374887510fa24d4158428584ae06f45544257837e15cc12b854d030a05040de8003050a167443a887d0fa21e942e3900305de05cc14c8b46850b15345848b05015e4a844aa4257837e0a12128ccb900ae326a0a0c1bd04ae2aa40df81bd15da000c56d809b02820942158c7a515d651941e54257837a026c0df825705620aec128809b0283059409883a30282185a165c24515e905060a083e129422122128cd490582015c1288b17058b0e7c0f74251821e09441228b2485832cbc0878b20857706fc0de8ab126925602158d34900690a661b28733071a412c1e54285837a192a12bc1bf037a2cc415593491601094e41f8b4684a321cc43e88cf0f4a3be43828b3080770c94159838706c6152c0a881850e0a183440c803b102e3294238952c824724d4091422f90261c120edc08f0bb906de1558b82813706d404d41299a461b242908c68824707346bd409ba72e048c0df809b037a0aec57c4123a682048c04d81bd037e2ca2091c1bd003a048c04d81bd15f20aac5724123813606f40018b4f1616043c9888b1a813706f4091809b036e15d40ed946f0f9e1f44467887510d226ec28b8129003a06fc5798b25072e11d20edc1bf00062c120dbc1bf1661026e09181850a8e06f41b081b7006a51bc09387cf0fa61f4446787ff102621d43828869003a059c0ed87330aea0e34a9e8ec10fd21ba4303851723ba12a441c863d045e0e8c18e82b1100e026c142867b113222743c9886b04ae1be435782e4845f0e342ba8475162d076e1d785ce836f048c0de93110252000c434887310ea233c3e8946f036e3be458141b7a8de2c4a091c1bd024606fc5584123824606f4ac1415197120aac5ce4123837a048c094d3410039048e0df81bd000621a4439887d119e1e949888129024604ae5de8ef9174d04a65d28ef9173d048e3828aae821f3be4885870481cb144416e40e186522eba041c4a515990206160891680f3063425880a4800702042a28079059a000c01a80e52a6217a422f818906f604ec0e1819f0dbe3a1417983df1c61020603c82cd0006004401a81230102020c0708511025616d408740e18252043c0708083059a000c091808100f200442b984e9006a166c43a91170556309c2908293183d043e0708083010201e41668003002200d40918129021e174c288812b85563082087c2cd0556309c614810f03862d92094c079059a000c00880350db204a428a85110ef6248ca078c2c82530b3407081c30106020403c8003002215cc01a81230b3621d43e882ab2a464e4460f40e1810601e42ef4083839a0dc49d582c5059a000c00880830a2201e401a8ace810707141668003002215cc2cd8875222e22a40408079006a048c56b8a6f0f0e1ba41e18ad5021e08bc5b386bf12dd020603c82cd000600d4aab81cd00f20b340018035158101e61668003024601e404080830a96071431b408381c2020c16680810006004409181290ba6070c09541439b064ee46a0412b8a22170a094c0e101060b34040813b06f601e40018123072a00442b9954b0b36055443a91170556070c5978b15036e08ba070c08101c204a40e182cd0006004428885b515c904a60708081059a000c09183950022552c0a6878d0386076a070c08103860b34001801101c214440408ae5096e2bb49dc8adc81c30b340408003024600442b9859b10e6070c4c68aec81070714040c079059a000c09180110102152c2a68bcd08ba2f240a186df24b60a644b7808305561f6a041c77510a203845ec4081859a000c09180110102020c094812b0a2205442da82ab1769054616680030022144428a8079024615cc27482530b6a0e540a881af10fe1afc15585b71ab905461559448825704a4041808100f20b340018123072a00442b984e92a96166c0a6815510ea1e3488b85fd05560a4c165412983da020a056cf331669020e0408079059a000c0918011010604a417b8251015a144409582ab0ba62ed2095c2cd000600442888515024601e41ca857304a604ac0d7887f0d7e0aac2e983331ab904ae166800302460aac1668003002201e427485d3289102b62b9859b10ea445c15580ad17762ef4134873106da037e174864f08a902b62b9859b055621d488b87d110e60e54aa581512592037c06e823d04a601ac09580ad057e360c398887f0d82004a15fc3952a96054496480dd0e6615c453741298106020403c82cd0006004409185d30252144434a4251859a000c041882882530e54aa581550556350c5d3810f1a81020e03c82cd000600441b88129057e53ac1288511039a2adc1b882bf29d62d340418b4e84a30e6c15f8371059a00442b9859b10e621d483081cd157e0ce45ad4129859a000c00881290a22) (q (ReplayFast.packedGroup 6 0x107a05ac2ff00b216c405a824b05fe0d842bb8d4902a2317c684839f044e1f742cf814b035102d667a8d0b1a9202d20a8c24b016a31646798241295a089ca9e91130a0902d61258515048a09043168c62806300940a8808f07a60e9427e844d088a02d434d87ed00610546012803904c20bfc02c85b108c6000c6a4820f02a209dc0db828705562df2143c5150c5609aa13bc7330aee2dd45c88b97173614542a580de84c300e40f9424f80b254520f9c0592aad07c61558b5e80730094053944704761a343128531093a00c444240078aee15342cd88750fa2000c4d88c6918ae16ec541839500724b24aa580dd000d05a60a18057025714546b293b91a7104a636b860081ff05a40c140f786c21b8c2788260813731d402b8c6a806345341fe81e2804b000c01287a7042a15dc0958031176a322404d8d670696128c3e787d11aea444c46788750b3a12946ae82771aee2164a258f2909e235c204dcc890006347404d8ce101ee35c41ca8187104a02fc2c28d771aea1ccc3b3830f08c103de00185151aba18d4047844d0896438ca2c409b813618946b8409b814e14546ae86350c221864047844d255a03dc1ea809b0dfe1b9c24940318256009410a85770006145c28880ff03e2093c3e787d10fb2233401881f302521b24a588d7b250212620f9c27703e611841848d6483e7338c4c68d7c8063000c34681f3296200c46bd88ed1ac500c63468031050e23b42308d64850f357c3bd93e883e734644768d1e83e3000c0f8946f29621f444128457093602fc6bd41f1850e346207fc12b0a22145c01280fe8257009410a85770f4e000c2cd88750fa2445c0958d1d176a32241b3834b03e607a44b3874320d2199c6ba412b804a08542bb87a70b3621d488b87d110e6000c0f8824f176609a40958b8f04ee26341a8412b804a07c400182150aee1e9c2cd88750fa2093c5d9911704d221cc467911300620d441cc944b24ce12440a686750dd2153c5db947f025507c601282150aee1e9c2cd88750fa221cc467818700060a94a378c6905de0dac0b9812101520aec125823d072a2094a4d878f1a46499c53781f107790aee0018025042a15dc3d3859b10ea1f444398059057e0b7c69242a580062e8441282e51779085602c800316ca300c610880b29621f4461388750ef621a461182a51376145c60e808f0c6a4dec22694ab07fe100487191ff04290a96152928c850f298468f424f86960d3a11fd113119e050627f944a804b009411f82af0282093c12b8287055a3172143c25706c209fc06c8c7d0716096212bc54d07c1093e1278cad0ee24a049cd91d9194e0c8c63e424f86c251bc3e88813056105062a6838b000631bc1278c770282092c13585170a2231ac1848c708283000c637824f18ee0e2c12b851718d6023c31a8141000631dc2bb8c75079e116212bc3610a9a15dc001859b10e612f4a3f8c66849f0e2c2bb8003049e092c13b8689093a31d415c81a905160a1c978877125022214850424fa47e093c12b42b78556036212cc32b090103661b0870501b2204212bc68b0c321dc427b85e70c7d09061b0854d071615dc0c3800308f2552c2cd814d10e621d43e88195032e047416782d704b2060c4038fb11cbd08fe12b827b055e2e0411f85170a220f4211fc00305ba2dda07ec32501f9052e467805f030e1ccc3ad87590c0e08fc403814b03e20adc831423f847e0904071425780060abc5bb835d04ae0ad640882b18656270212bcb810a8e000c5bb9113119e209416e8b890a2213842c28b82801b0e2c2bb859f001a06a20a5c1870e6607c440382b502b5003602f84a710861ed43e2800c804b01641588257004a01640a582af17c9052e0a5805928de52c428887d110261c14157868517d62f9c5ef877b1029052e02c800318122f74603851709463014607808f0c6a05063bd844d0d2e463a012c5e502820aec0128e17066652c40a5830505564a045f342bb85e651bc3e88875148a0abc5f642b180b2179400182bb104a0ea41e582b107c22f9422782ab17f1113ea23823b0d1a161424e88850c6a023c22686a7090604221f0c1270656194a0a5c14b0062161c62442bb80b2209415d814087532dac288851707510f2e60485110a2e302c5308c0487532d9c5308b6c86fb0aac125437b869632241a7d46f18d10d2e80182ef1ace049c68d433397ca30dc251827718850c1613b8bfe804b21d415787d100490bce4a28c370b3621f43ec900317c900c691f833f00610b965da879f017e2eea15fc8cf22261e9c0018c031a3a2e8463489e724ce1394a2582ef02e60dac33a810d024a0c147d6823d1a3e07c415f42dd871615dc1ae832b01810aee02c825705620cac26c42b1988a52c462886111279095e02c82af16b9050600182af17b90456157832b2ada0f2c5f6409ba9fe0e842ea802880b34e5c02c408d8bf62d1202cc1bf0282026c04681bd003a06d42c4816723e24d0401a86930dd2095c02c870b0aea18cc411875911a623643e887a50e0a171a02cc141013602340de801d036a062c256858902ce141c8f8861f022a01643748257179241cc2278b2680b312b402c8876850b27bc00e4257837a000c5768b13037e06d455f814105622d1a0a0c09b037a023430e801c811b06d40de814104ae023457681bd15c655f40df809b0006) (ReplayFast.packedGroup 6 0x145c465880f11e9048e0918b1082532b3c08a8ad481c71dec0f086290e121cb202fc7330716061c43484ab0a2221cc41c826b252e1d5428d954b08a2114c02f860701c5029611f8810801b029400681b6814b04a402a80070ad6062402c81f5000e04a41d981f3001a015402c801d014a12bc107c573165e2c942a585150b3502962b581890b16029441286890ee24b741ad876083e704a402a80070ad6062402c81f303eb029434484b325ba13220f9c873222604a402a801d0ae607cc41280db03520e149ca41f3800e04a41d98875222e003402c80031806309c1b281150a961d0461086bf027a12bc3b884e3183a438c28a81e920d504a60068129036f015456f41699aba358c68c8157227904a60018059000e01540068128829718f433d87f9114104a69468ac916621c54597854b0252230c46591172226233c407859b02630504230801c82532cbc2a58b0506ca118c41081a5095e1afc592932100760072006c13100aa0abc0948aed00b22b042bb8007001a164c57588f5095e2b849408515003904c602a82af02522bb40018adb001a21f43d2870512362b72094c2af00aa001c006812904e22baa094c055055e016456081290aee0034003818911ea12bc57085150509037e31a91fc801b0abc02a800700b22b045728577001a2bb409888691376007428b80df15c104c60018adb10ea445c89e871515d5003657285470aee000c56d88f308c604a476088690b3a145c38a8aeb227a230c99a879122260032094c38b0aee000c4798873097a444c4678add03521fa4145947f15b1048e07e8b20822b17fc43440df831215ac05284b30b161cdc22b84490e061c5c8f340d38d1a034a05fc38d018102d619382e080d70f7c0698e3080ab070c003c14b016a045400380db00aa037c03581310aee15343b89329070a06a41aa87dd222602fc3e89003044e35b205ac115000e036c02a80df00d603bc09889270169045600380db00aa037c03580ef026202d42a68115036e139474883550fba1ba40918935017f321c11a8c8e816b15dc001837b0f9e444c0d48385272a06da035c05922e6037c2a68055000e036c07780b50aee01ac2b182ff02ea04a406b8079036e06a496487dd02d20e7c6bd406b800601ac01c80bf03e101ae06d8003017e083c03540b580aa016405a821480d715340c280030e660e6427292c90fba444c3e8911700d607cca378c891aea529ca0f874283e734741c18d2283e3360c6bb94b11a4904a607480e703c605d4258812883df15dc2a683550b3a0e5443a87d102a106de1cc839519d10546125946f19c1037e06f814b80b245ca06fc05516f6001c077865880ab01642c881d300aa001c06d80df0aee0e2c0d491131022467c077832b02870ab412540df81be093a098c0592aae037e077800681af057c098405580b216440e9800701b601542bb838b0352444c40880ef01ae0d7415840d780060df45bb4055800e01645ae80ef03e100e69408292804f1dc43458e2d0df60152012c8d30fba21d40a0859a800f01642c881d3004a00c4003401b8566508495f4007804a009c0038059003600e406b854d022a4a340918c8701be0e6402c928d05222654647800f119e171479492670dd219d42e491f48247153402c928d0286400c25187cf0fa2444c46784d110ea512c794859b0dd213c40914143830e000c68d8cdf028635a44998461117234ea0a1c36b0732153402c928d277234ec4ca8d6d0076356c047937b0c6a17241fe8d8527d5045602c928d0ba235bc23b87cf0fa2444c43a859d094a35941f28d7d257e26546a140d780722ecc5de8059251a035c5db80df84c6126206bcb7b00062e841b293b9174e26545dd82690ca2230c11f82e8807301649468b6517c230a45f98c1f072e548c25187cf184e233c49c87588037006c003c0d700b200940138039016a118c94680031a92076c10782ff01be050c08a80070a2a322a0a1c3990a9a358c6af839f11a61f7443a8f29034e13c42cd41159a92076c17f80df0a9a118c08a839f0076099c6714115873215346bd8515048a050c3aa88730cea1d9c2e293870939037e6c18d65058a35f206bc059004a009c05a928d00062e845bd8bbd06ca0bfc5db84631a92076c5dd87db00762ec205acb651a92076c6138c1d05fe0e7c0f78c2280771ccc28a80de804f009401380318d1248043f68771062a18bc95b86a2804f009c32380270062009405a803b01ae0ab412585490aee0abc62c8c65094a16740fa90730c5a19d437487cd18c5035e06b82ab0a922e245be84a501ef547c14581f481af0abc5ba403b91fe1e642a680d7098615dc02c800301ee00ec1558c930a2a327c13184d11022045201dcd8b0a2a36a413189331b5e00ec6a740f7855631b206bc24b18b633fc67582b719a2316c12589330482145467c40b583e6009e018801b804a006c04781090d1a1fb490080d7002e009c46e88ea8037009411d868d093a006c442409b97ba301c2518c0e80632094012803904c200c40ed82ff06c2153402c85b10ac602d40a5896904d64bd4054949b22ea192404d82ab19621e443a1409b92d215dc28a80f706560d8425d80031a520e9c04d414b85fe12ec6a481b70c86000c0a5851502a106de1558c9a82a315dc12084791c2e1ddc65c414b8a9a34ac69b8a030a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x71404d854d039a3ccc1e186bf0dd202ac25181a51186232c88988cf0f463ca40b9805704a6246c10f86a5163102ae0038779000e01541e186e9039a00ec04d854d002636cc0e28b5b1e52234c46787d10a1a0bbc0b989cb1689026e0db8007002636cc02a803b038a06c455e8f3307861afc37481a51186444c4678f29157e246c10f86a5155d015602a803b000e004c0db809b1b662cec251854d00062c1c59985630f0e02ac59e891b043e2c5c00e92bf0fba1f4488b8dd5103e438c0ae40ab960e03ac0f4831b1baa41ac58b88d30fba0d4c0a0801c8137001c04d81b7007601542a6801300061e1c4b786bf034a232c4078245003a087c46180eb06a61344589831b1645026e00181b70026001c6d98b110f0e03ac0f4831b20d62c8428a83530039015602a8007038a06dc559405580aa152c0db803b0aee001c00981c50f0e25bc35f81a51196203c041c59d0b36129428a804d156901560038013036e07146d98abc8077015400380130076020c00180eb0f0e18d40f49047046641ba041c0070026071402c800316c2303c02b809a80ab06dc0038013038a01646e2954901aa1e0c0fa856506ee000c92f81e91f1100ee01d8779000d00ee02c8007002606dc6d98ad51596001c00981c500b236cc2f4878712de00ec35f88cb04bd00ee0038013038a01642f4880f007616742cd80830a2a013617f801c807715d456b40138076004c0db8ae48077004c003803b036e01340e280070482015428b8511003a087c05580ad170e2df4067913c815b51bca5887cf115e3262055cb89296232e202ac0ab0481013600381c5002606dc1208013007606dc00387830156144402a8aed003a01344598aa9009a2b74a37940f05661f3c35f8e0f05c50156009803b036e001c1d78054815715dc2a3859b10ea1f44a378aa880ab2aa40fc8367015501365548ae106ce145c055403b8026016400381cd1581004e00381c5002606dc0038059000601345e68acf169a1e1c01d821f0dee055c0d286bf12de02b201dcb4d156e128c5858365179a007401d87790ded00ee2bb803b166a02b41e186bf0dd20152026c0070efe0ddc00981b700b2000c5678b0b156e061c1b28dc52762178406a8b3f15f21f3c057823d072a389440382b329c62c6a009c007038a004c0038f3301821e1c001863509de17dc0db80590242085400e821f03d603542a3836d1e661afc3a088cb0f46230c46783c30dd21e1c02681451e5222220a2caa724c62b32026c04d1589048600980070182000c1e186e9036e016456a8abd16220dac055946f0a221f3c00e88cf043e3ca45ad40cf915e230a060c007038a04840db80130182144400e80070f060ddc00183c31e6618d49d888b30d621c1c0ef8dcf0a52149c06794e5044503060608365000e0ddc2a380ab07864ec43748aab14de012c55f4121836e004c02c8aa70182001c6e28acd20e21f4443a954901aa1e0c0938f7507863ccc35886d510d21c3c0bd881b003903060038dc501aa1e0c02c800303ea01360268b09155a14440579003003a1f3c10f88b31f262c4c7078b028157151c09380c08027001c0e280130a2e06dc001812101562c1a090c0070026145c288837727e606dc02c800700061d3c267801d15ea1f3c10f898d167902ae31c8ab28027001c0e280070a8e06dc02c8787028a004c1b580ab2962049c0608ad48157000c56285770b3621d45888b07222e25bc35f84cc8027001c0db81450026007410f8547075e01640018aad015615dc2cd8875222e44f455e40ab96e61e7c5b84013836e05142a38059000615cc434887310ea444c3e8911703720daca3782ef2006065c5628b11160e0484092803b01564afc3988df910fe1b0437b8b0304ba495c0098395049506e60db8003155a045455e4145800e1e1c1bb93f30372001c1bb800329ca51ec0a241b9800e37142a3805903720864a3787d110ea166c299958c8433001c1bb93f31b8a1e1c2a383af00b23f54025958d0b3621cc4678219003a1694555421996e6241c5b641b980b2000c026caad158a01345844145828a3f3a0dbc1cd000d03062bb84db0b3501560dc8740809b15dc2a48218801b2d9c1898c32800f03040db80c100b2003402a80070a42230c467804d04c612945648b250aee0982131c5b30aee2b22026c5211196203c46188cf2226152400e804d0b362b240a092bf16624e7458a400780aa001c0608b2e84c34a0438d8b30809b15cc2bb8c22800f001c02a824f00aa0304003858f1652001c0f086290ef6000c02682158a2241ac87e822d21850036060800d00aa2c9a05ac36503d202d2060c055042a15dc157800d000603048ea8ae30a920904131801d04d209842ce957d0da62b72134c549071615dc19287050dc6204440b814d2226203c0d4859d01b65104abe4263855e085402a8003018247540068ae3048215242bb80fd04c221a42cd8add15ca246c576823f0569098600180c123aa08541578055048221f43d282b08183015400380c1049f281400e40c1800e163c02a82af15ca093c1ae82150aee09842a48003000e01341c581870a2221a425580c110e621d4427877b26ee41ac78686bf05ae119439f4261855e003402a8ae2849f0154157824180062b6a10ac2af00b2015456041f580062b1205fc575017d07ce6d78d8b227a) (ReplayFast.packedGroup 6 0x5a488b84a50d91053e2c283990aee15342ce81ef1e6221cc06d86750d8d05060ab875302560364006857701c205040a79113119e512c0a1815908b6054625282351abe058c6ae414f8a9a21cc0a787190b3505060068399025603642bb80e10a9a16740f78f3110ea036c3e881510cea47d4144412b823e04ac06c800d0aee03842a680070452360c6b28d6f094a167443a87d1222e4c7c0f493e48257038400680d9023e296c2bb854d028204ac26887cf0fde21cc461859d0b36053c6ad8cdf1a7635b468d842f085a07f419388e50471053e2a68873029e1672095c7530aee15340b9859d0b3604ac48681e482e70e6443988752226233c0d481a724ce036c0ac867524021fb440f41418aee15344998141028621cc2cd81e5029f003c2528d6282870e6488988cf0c7606a4933888512b105061cc85770b3a0d54798887301b619d48fa863a823f0c4400340d9800e072c06c401980320d5a088c38b0a9a1454122862d083d036600380d901cb031433582970185036606c800c814b02a405285bc81b3191c06c8007045204440ab857701c20644072811f028212946d78da31a5e086c28b89ba828315dc0c883c51b26367400885110915047e16683c5094a07cc6d140e581c2044406c82ad0496095c67684a519ed03663238007045204440ab80e1055a036467a84a519fd036612580d9023e129467e8cd101ca24cc1228cf8823f092c06c838b0aee15346798ccf03ea0394a5689330fba166c0a08cee822303842bb854d0b3a04440ab80070452047c1568142823f15dc2a6859d10ea0e2c52d81f5023e092c07b8d36828721d43e885a1049603940938d04822321cc43a91130fa2167c08885a081cb21d43e885a110e6444c2cf911707160d842bb854d026221fc07284c7029d03961c5854d02620932006c0070396003400380e5018703143a4866b011e18d4061937a81cb001c18b800d800e06f40068bf3183e055c61380e10a9a08a4614928d072e050c61080e518060044288913b23410396093913d01ca230c4658c23119e203c23a86b51839050e00381bd001a2fcc1148c29072e4a3460f8157184e038400788cf0eb21ba40b98a5b0286300a0b9c229011e25449bd842b07b20fec6118897290a101a0a1c007037a08a49468c29183e055c61380e10a9a3074252859d059a0e5c1b7818510e621d446791170eb621fc6fc86750d7e192409a86a7290e083416981a4801b07e40b980e1000e06f4114800d0ae615d44a2801129623042006c007037a08a42d880e106c2003404789510c6a4dec81983fb07fa4c7c10588131e9a0ec2006c1430e7a0644a58800d0372129461b417383f212ec00381bd01c208a40fb85730aea56340088173126630440fa822f183507de0708007037a08a42d88211015615342ce8215011e25449bd83d907b60fec1fe889700521b3406b82c90dd2050c16694ad03ee49142f98c1a842b16c41b081f514b6204c1d882150446086460384a5180908661b081850432069410f4223987a129461a421f8f9e230c91685a084330b3c1689316842b20045fb4211800e21d4098821b03ea301c6088635046a178a0fcc007037a0a7c1568bfe83eb001c3e89117263e16840f4c87f22864b4a0f2cd5b0a2a35a208fc36110fa1e9408f41b98b620d842a681850b3a21cc43a887d0fa21e942d0946f07622fe4622818f859e0692098c36710ea4b5c43e4019803204c20b9cc4b07ca3112030c36f00c103860e180e102bb08a400340e1800e038404781cb046103860e680e1177a06f45b28399251a001c0ae8bb1036e2ecc252859d06aa3cc443980db0cea12743f6817304760a245c74173a70e40dc44240e1800e072c070415d8a8a06e40c740e18c8e073400381b703ca15dc0c7815d17862f2c0ab84a517b2167443e87a50ebe03840b9415d800e06dc0c781cb02b9063e5e4831104f505760f28007036e055c0c781bd02ba12941568b9082bb15dc07b815c83cb001c0de82ad16be072e1239283074223aa0dcc66b042106de33594a30e9106961cb8733045505761258b9b16be0cac0ae418f855a2e4a0b9cbbd055a2e720aec59d08f61d7a070c0e10656240c5d24157853e001a0a2c0ab131d04c625a870c8243152c398838b0aee061c1ae951f0b3a0a0c43a887d0fe6445c3d2939305a22702075c203057900ee317803a8027163400940cf8cc621b203cc56300f103062bb835e8167063436840ad8496331a008c2cd002102ae059824881530e24135409b869a079202cc38f039501561c094be809b0d1c30a403b8d3e1ef2009c18b12e5001e01d800700b207140268055002606dc0548aeb158215dc04d800f2226233c05580ad1196445c407859b0ef204c457640ad8b5621fa055c09b0076001c02c81c5009a06dc560857700aa004c575957f0b3a21d488b887f15c21afc3c3896e815300ec02681b715c5004e0038db3002501562a6854916fd013600981b7009a001c3bc80ad0aee0154055809b0a9a004c01d800301820e94054805704a231d42dd87cf0fa208fc8d040c18aee153464d8c990a4a166c1cf88d30fba0502056c0550156026c009805900762fac02b8be28157102c02d81b70136001c009803b1b66063c00e824510ea0e7c575409b8076001c0e281b7155101566e280068077004c02a803b000e)) (q (ReplayFast.packedGroup 6 0x1bc3d6835d169a144419580be80ab00d40ab8007036a01bc0f48055159100d60ab806f0ae6000c00381b5048e0dfc0ae8b5b15ae0da408a8b4f0ace071409e8159166202dc07e8b23005f0e8406b813927ee03fa009ca1f0ada091c1bf8189074202cc27d829d0272140410180fb054d003e2c28fad01f6004a001c06f00c2000c0068057005e003c01a815d15e62aac580838d021e047c5788aff053204c4165405780de00bc02b406f801a06e202bc00f000600d40068aab00de2be2009d05d0ad6115c29f84490806150c06484b30685003e030802f0006163401a818b000e003c0418057010219ac1ef84fd0f36501402d80128103003400388370102000c01a810f0aea045423181b10b1a0e5c4888ab716362574a5681310746059433a86790cee1d642ce824512fe417432f86eb094e2cd41fd8845087600b202bc73d001a001c41b8ab103d20e7c02b8875041d020e0078081001a001c41b80030b1a00d40c582a3014a19ac3cd82c107be035c3f3400f855a02340418081072e003400388370aea000c5588b27001e233c3ac8ef90dd22c541d1945b02ca035c07c80f3063a17340f1833d069a060ca548dc8810700340038837000600d408a836901020e5c2ba8083167e2adc087800f030a52b458d81a50eb20e8c0b28598811b02040068007106e06c42ba8003006a0294054831105822af4a2d816501ae033407c80f30b3a078c3d9808c819b06141ae839710e621d443e87d10f4a2a0c0c783b081530c4459740a5801a001c41b829f157a01bc5a64083801a001c41b8ab100de2ca2040c061055a05740068b3080df058ca374061837e000a017c1b5000700340018ac3000600bc037806101020e5c2a58007106e2a9c04180a515920cd41dc8acb158e145448740a5800e19ac41b8573014a2b144cf848b0a2a2b2a052c3970262091427e8aca8107000c017806f00c2001c41b8aa70ae62b3400788cf1df22b1c1dc95248103001c41b8573154e2b3c4348115079e21d45628ef906f20ce4563406f800e00bc0018837154e2b549ba83110ef62b145678141104d0186001815d15ad00be00181c52a490046003883702ba2b5c4168ad50a960dfc4348511022a21d42488ac5222e1bcc09d81c5158e48ec4978ac88007001c41b802f02ba16440018b01277201845784003805e06c400388370022000c0378081014a19ac27e8083073e00962bb80248107001c41b93b9036200242bb8aaf1566020c0a18872814b000c017801100de02040038837277206c425d80f7014a03740668ab3155e14541dc80a9156103de0d88007106e0e549dc84bb0aee03dc1b781af10fe1afc0668b09097e2c62066c36f0e660e542bb8187001e077406640f7955a0de40f940dd800600bc008806f0102001c25d80dd014b20dc9dc8ab5163202941dc8b2681bb0da431a8007106e4ee40d8857701ba166c11f800f155e0ee41568ab081bb1ccc1ca8007106e15dc0c38873068208fc0ee878701522ac4066c36f0e660e542bb8187001e444c467823f289613943ad87591c2e0ba420f815301ba19e433b86eb10ea19340f884368103001c41b93b90b220184590406f800e20dc0ae8b5b157e01bc5a3866b02ba0e7c27e8875048a2cf2037c15d000e20dc55f85770b22003c88992bf164601861dc81d2805f0044001802f03ce20f4003837f0ace04f40cf80b7106e15dc0ae8b0127722bc406b861b01fe245c0378af50c76145445e402f8372001c0e280030022207401782ad00ab4ee41bf8159016e04f458a80d70c3603fc48b806f041e18ec439402f86fe056405b84e902ba2d6c5988055162653ac338802f0102296a02ac73106fe056405b813d02ba048402c958b1646035c30d891701fd004600383110007033402a800304962be457f94b11555000e02a80cd00062f340088b4d156e2444003883727722c6c1dc8b29014a04443c893a900c2137c59a401180aa03340fa80038aee057437b8b4f157e2d6c001837900220ae443492bf10ea0ce459140cd800e015406681e5003a07dc0fc81c501ed07e61258af9022a2bfa07bc1e5003a1ccc3d68577030e07d459f8b29169a1e4440693a901ee02a435f84a508ce2cd499886e904ce13ac8f041f583ca07d400e41f783ca00743d6815d169e2c045ad8007022a21a4288839506fe2c4c43a954b0276445c0aa8b23038a48ec4978b3080ab07dc003859126ea1dec02a81d283ef20b400341f5893e21a20f9c3bf155d07c63e88367150611fc26940a58a9602920f7c37f0dc1048e0918ad483d32cbc08a8b2882c71f440b141e7903a001a0f2c009000d06e641b8006835325d442e40cf8c6a033c2774055a98e0d1c02a4151851e05420b9c28d0e5905a632b85a327c21b920acc56729f9006e0c3801a829f0d9c16681e71ff641040a7415185660e4418641418d7e05020a7d4671505040e1b2810282831444176412b8d1a08ec07791f480b34afc0aa818706ba0c94159805881c318bc356400d839a001c0e5800701ca191c00640d9a226233c31d84e512be499a006c0d901c2001c095814102ae00342748011045207c2006c157028204ac06c80e1000e00341148d8302a235ba006c157028204ac00380e1001a03642bb854d0b3a21d41148d83227607c20a0c12b01b203840068157028213a4008814f08c2) (q (ReplayFast.packedGroup 6 0x1cc415980590d32340c4a18ca88113000c3b8926304524e6c6578be92a1231fa03fc0030ee2073c114914b0072196c650407d8006073c0d080890132000c044807d039e06f40518d35174634c46968c0d018631cc03f8073044e09fc06c40a3839e0294044807d0006073ca588d9f01860abc6544089839e028c00181a10111028e03e8003039e028c05284a3296232a40e582ad1a05029600182af055a2e140e58b988147000c5d182ad094602b40e58c7281371b0c28982ec8103000c5df94b11b1d01f600181cf034201f404080999b56000c0d086cb055e32d2040c003037a01f40e780811b5a076c0db89188103073c04d809903b606dc040839f10260cac0c94099800654146d28bc7187215e408780991a99026e0018d2d03b606dc1578c728103000c4d0407d8006073c0d0807d010202261578cb503960ab46864081800602041578cb703960ab46874081800606f4a82855706c2128c044809b28c2194c1d8876f05aa204c35f814f263e2fa40408cae8137000c0de95050136311c06080988137128c0de8579055a000ca82809917d2072c5fe4099a95a491437485c902862044195919e8113000c63982ad039602b203fc0031a6230349dc8d1680fb000c0e78ba317ae06f45b7800317a2043c5d5807d055a2e6203ec38d06ba0962039c5790e6606142ac82270946444c467944b09ca3ca493386ef09e620e404c814a80ab05542474035824e12ac89e88c3119620e43d180350331003e0e38015001a0074008800f00490056006801d031200542b393211116232200ac003036a071c006801d00aa2c3c5ab8b4b0d8601cc940801480e7000c0e38b57036a2b4c0088ae9168644b4461800d003a219c5ac947f00fd0156006824e809b09bc29b804d12a6109486e404d886205e2012c003165a2ba41558afc80230714006801d06fe06240088025009a22ac897893f033a031c05b86b30b0a175ca9d9400809b0094008800d003a01cc026807d00aa0dfc0b6817107420c7c4bf832e80fb0034433801c809b003400e801100e604b4012c00d003a009438580f50e060152012c011036a4b8cab1800d003a0dfc0c4884100e6028c052802502da05ec1d6819f0a5a0d6481d872b290e09ca012c58506fe06243f28509033e14ec259947b004900560018b0f15fa2cb45ab8b5915a61ebc5a540118022003400e80a50e16013402a4011814a0054026800d003a01f402a816d1a2a027c9c3801080fb003400e816b0e2501be00194b4802b0dfc006801d00fa091c037870b002a22ac89781ef04ea031c0cd808902c249c2044c3450135015600181b5038e2c3c5968b5915a62c7c03f835d266a207402a4015848e005420080890f4222ac13a407f800606d40e3800d003a2c3c5968b5716b22b4c58f8b4306ba4cd42aa805526464e4a03ec1b5001a00741bf818900fa01fc054816d02fe05ec0b083ad0c36067c29585ad00de140c1a4862f07b902a6006801d036a01f403f806f0e160eb451e837f0a5212d427386ba80df0034037801c80ab000c587805516ad01fe0b58089113601fa03ec00d07820072008c50925321f9425a801080df4d441bf91df23ce471c173404d836a003400e856d022e03d428f86870a1601340378405143e471c09c406f8ada147c07a837f075a16140d5883b0a1101362858d1500fa188c8e38171009a499409c400d836a0032030c2c326a50036001806f001a121c0e38ad3163e0184052d2dd0019023637f886080df071c03740838b02150a037c003161e07140374081800631fc0048cb680df020c01f806f00062c7c1b481b501022b4a041c03f00de000c00681b515a6495c5ac950506d20962040c57b01f901be0018b57010201bc07181b500062b4c4b08b1e810306d400180811a7e30949dc806e8103000c0718d7e80df000c006806f010237049b7800306ba15ec92b80fd1aa90206006800326ce2d62037c0031afe4d9c6c04061a7722d6202fc00316ad015e0018b0e80ab44f45a5400d838e000c57e82ad001900fe0018b2c806b1544361846908d628441db402f80060abc574400d838a0032012c1130e8d003600181c716590026193848c800f00fc11b4003801a001c0018025000e000c9d18008804b0dcc9d840138d7e02d2004c00922e5003e0c4868d001d004609c80170b59002600681890006001c0378247036a071401a805700c20e340048ac500224e8402a8ace8013015c001800700de071401a824706fe00240ae93b90026079c0ac8147005e2c0c36f8a5b29d604cc998834505864e0445f401380de015c9dc80030312001c0da81c5006a018400985730f5a009499e85cb1632017c58d40258f5a009488b87330ae62c4458583630e861d04288805f0dd901865828ac90b964ee458a40578026000c00381c5006a01bc0da8247031205745898b5b15ae2cc42e5854b07162c8c95f81550fc6552c46b851127421c9402ac0d31d79004e0018007038a00d40da806f02ba15b428f937d16262b149dc8013160500d601a8157036a01bc02a810f00ae00bc5638003000e06d4037805506ba15cc0ab82cd006a015c0f39565005e048c1bf813d048e009488b87430e82192435f82751ff6138a017c00706fe056405b813d0ace000c123802e80af01bc094806f021e0e341ae800300ae045412c8b1a80af) (ReplayFast.packedGroup 6 0x209c19886bf14da049a017c003005d018e3bd800326ea018c36c87950de2503c093814301aa030c8be809d07923e32055c5790047008c00e4097812e02b405580b11ebd020e2ae84570105030e0a180af0199021e3c291e4808f1a6c4384023810e011c215863507f2008c0f58862810f4d04a3d4047838206f404e9341075606d406681bf007e0d840a980b302ce16240ab8047024e18748f88a5b0dd2015c01a87050566030a023d341037a07040da80cd02a606fc01f80470d061dec02b82ab14da229c07a4047838206d40de80cd0aa64d041d581bf007e02cc0b381ab00be52c402b93dd018a25bc023811d0652194a023d3dd010e059c0c182f1125200ec0238617068a0cec3c4403ba5321cac01d8728818b1b7444b80248187148c40840bd807e0ab40a940b58cca0f8a058c0ad082e3daa056c097015610b420a8f60815710c421784a0812f0e4c97e8433083a439a045d0a9217211bc7c84085839e0002002c559071a064c3b788130d7e445c002872e81030e3483d4079809e2932031c0f3000603d202ec0dd039e2aa202cc55d0cde45da00dd273232e227a00cc55d1f09000611481c3003200040e582ad0191000600c80010006072c156814a800300640de801b0002072c040401b8032072c15680ac800300040e5913b11a61f744098f2924ce512c272875f0dd219d40a680db05160c0424e80ed027100660e680bf0006073403781c301b206f40888001039644ec13380c68003070c0de81cd000202ac00180590222036403780f92962048c11480bf073215f40e5801b00320f9403c81b30d6621fc6fc86bf0c9204d202cc00300b203dc0e18147037a030c02e812128de1f4411481cb016a099c0a5405d837a000c02c80c3071603dc05581cd038600c400c84ad00f211cc0a6816d02c2017409681090e0a036c88a405986c607340e18031037a02ac11481cb02c61b14031893300b201e40a686b302d602f41d881091022036c88981a301030ab40a74063839a070c0188003000215bc040822902e206f40b183630156225c29a862f0d4e19d403186e90e161d5c46c87a502b205ac4e040638c5e000c8e3872b054217d44a8804d00c502062c280ab0e721bf425994d7238e11cc150805d123e1f0c0844079895a1c4203ac8ab02de14d2031c0c10102026202cc0ab00330a8404586b3096a022c0428181020e49c408d8751067a523413c4001836e000406281c30156023c00c81cd021200c402c4001830e02ac0628075036e01e40e680e901de018c1bc8a2f037a0f5c1ea895b00520bac00089b302be046404b80b10b2e0eb42c5847c81630de499d896d035a0fec2254097818a0de4031818880f302ac062810500eb04240bf82a1010e54e409b8529118e20d48a94063815604fc09782a1028a042202cc0c5037a018c2b183a502ea454c03a80d700f219140988059017d018e07481c301de06f40ae811101ce036c0c380630246000c03781c301b20dbc2ac80c7072a1cc412a846301fe40b48b580190216045c2bd84ab25a21f743f087d110121fdc0ca8197012e049405887b10ff6132c31e824303fe0a520c4c2c30f3905e633e947a82b305640bc83b0830f0314335848882f71104024921e808309940204003800606820bcc003131505c6001899282d7000ca304163800654120aec00329e1056600192f682af000c58f415380062bf20a8c00318c1053e0018bfc8297000c686414780062f520a1c003168505060018518827b000c28e41398006335a099c0031a8d04c60018d3e825b000c6aa41298006363a093c0031695048e0018d728243000c6da411f8006365208bc0031af104560018c308227000c61c411180063092087c00315a503fe0018a3681fb000c6bf40fb8006358207cc0031a4103de0018d3281eb000c57440f3800632d2072c00317d1038e0018c8c81bb000c5c240d980062ee2069c003177d03360018aba8193000c5cc40c780063392061c003189903060018d98817f000c6c040b7800636b205ac0031b8102ce0018b58815b000c68740a9800632da052c0031b35028e0018d88813b000c59c40998006349a044c00319e101fe0018c9680fb027408094a880df000c0e78d7e80b3000c61293b91af100e639c873b005900160029477272500d60018b2d163e0c94587401b800600c40de8c25034235fc3988d2117720d9c6bc8ce5072a00d41148c8d047a4e7400d8d3e806b000c0188bb91a4206846bc81bd184a33946c08d7f0e620d9c01c80351a7e01563798395003605444a34035800634846128003034203946b58d810af635fc01a8d730ab20d9c06c87cf1186529c5418e5711ca4e6443f820d0d7e0b6c0a740358ab21cc40c280348073000c0188bb9037a30946728003191a08f469081a1072a36046bf818511a235aca588d73073e099a018c003039e068403e80311b761dc40de8c4d2736000c1c58771034234cc0378d5506160acc0aa92bf0dd21f7c716880526be0c1a018c003039e01f43b880310452452c63982ab015900c6001807d039e06f4a78873100622f445b780030ee208a49cd914b23b22e145d58b990dd20c9402a4031800601f43b881bd039e068402c82290b161a2401c92f10d561aa4018862f0ce6252c8ad405980061dc40e7807f011236c462080592736354202cc00306c6)))) (q (q (ReplayFast.packedGroup 6 0x128c05b40c38d620bea011c049004503062058626817b102c0a040b9881604f205ac40b07e9001e21480068167109c00340b1884a001a057c423000d02ae2178006814b144c00340a3883a001a04ec41b000d026e20c80068133105c0034097882a001a044c413000d021620880068103103c003407f881a001a039c433000d018e218800680c310b40034031875e00c202fc1010b29015e2f5817a80ab0fc40014039807223a2026c421000d00fe06382a901c500ee15782ad02a100d60e1802f838e0022013c04d089a001a009c471267d000e001800880230004004400f8896025c003400b81163e342368f8e8013003c004817900210026008800f09aa002c01a80f50166009c02f803f06c6004c0ab800f0012004409d802f00c205240878127266a09b42a8874102861afc2b5929b1252485405c86b300761ba41948080806b02cc013805f007e0d8c0098157001e0024008813b29d2050c2aa802f021e018499a87410d7e24a419486e301020534374803a805f06d400440278e7a00ba009c57d0156043a008c009001b003400e400f801e0022003c011000e018c07d401183a2073404e4007800e004c9408434800f02bc0088007004e004c57080351596026c59987b900e500d6013800715c20044009807f00aa128c59981d500ad004600a80271675001e00382cd004e005459d801300220154a588ddd1669001e00380350026009c0e38055002a2cec02cc78506520012003c013004e2c1c1d781c11596001cab0401b80b245d400d91ae80e701cc02a407f8376004a039c1c70025009e0e78013813a000c0de8013006a070c02a807f023e009c08a80c1055602240399257014901fe04c8013006a19f400080a30111004e0de81150132000c0608013023e070c26a8055014a096c013c08500fd004e0de811500261f7488b8027055a0222051c2ab00fd009e00180c12772029401389430146148403f4099837a02641d781150656070c018838b000603041b183b11022204c3e89117227a04a494081c3095a029402a87b7206d02be05281cf1679026e29084a3055609b44618055006a51fc0e48af480c707440e78b24809714a47a140258afe0dd200ac73d002a1df40254015804a1954330877b02e600542af80250ef618a40ef8f430d79015e1558af4802b538c02b8003004a199c2dc801480af000c0044025804a1dec35440258efa000c012862903c20022012c77b0d5a1cf43be804b29c6198432a828d0cd2000c3bd8727004a1b542c140559566073c06940358266073c58b402387d20fcc1f34013a57e0452005c1c5001300240df8023007e055c19480cd0012004c01180350166055c01f838706c20ec440888cf001500d64a180bc804700d400980230cba02f201ac05f004600d405980130012033401f838d015614bc02b8165074652c4a568127248a1d6c06b86e90cea0c74a6480bd069a03c407540359d120022011c1bf0011004e07a8009037e0abc01f400b9df2008a004c32d016600240a1810f019a074c009800b00aa03d41dc803480ab017c0c28035073616e43368056801703340048143065a074c009878706de015400580f5015e400c11e86511175002e08780b3073215f4031800b02ae026c3c380b481374f740c4801d023a259202ac1d3019a043c009832d016600240a1839900c6002c0ab8787076a0d1c1a2836f04fe1ccc0c2805712d6015415980f5003a081c19381fd220e049c04d86e9290625ec396409ba0fe05f437a4063830a0dcc1b880f512d6015a009c1d3021e0cb4059857d073200240a180cd030a054c1ce829b00be1e1c9d8843f0f2e015c07a88d1015e400c328833727aa1f3c3e886bf00261ca40ab86e9064e018a004c32d0011011ea379137076d00260e9878701620024059810f019a026c07a8373298e4f7c3358347008e1ab204dcdc500be15643c3805706ce054c1cc8733030a08f404d80c30fba1f4488b87f327ca0b54140409b80be015c1b38153030a049c067946f013a1f3c04d90c7003a51ec0ab40c389ca036c2be8399034e05343c387330186007402a8157073625fc0b480e109ad030e3628fad0cfe06a2058c1d30f0e111c0ab81d3019a043c059856900be1e1c1b88909068a53ac09380c301620072061c36f0ab215f41cc92bf128e1bcc0aa84ab0fba19d427c8f2d222e1aa426393248163074c3c393dd265a135a004c1d3087e074c06680090166043c02b93b10f0e004c3e7946f024e05a47144013867e0cf41ce857d0732444c46781a709ca053406d831d26fe43c2004c1d3021e02cc06681570012444c27292bf0d6d00269d8837301ea012c0ab805701661f3c3fe93e528de0474093801300120072009c56300264462056c78109d9003e0e2800e80c7234c401948e809700bc01a805f11d603f40a58001055603ca01ac02f039a017a017c02f053e000c6e2814302ae03d401a827d038a054c06681bf071e08f40c2836b021e07b405987330afa400c3e79113119e201c272944b06061d7201ac00301ea055c02b81c5019a06141b280031b8a050c1bb87832282054c025823d0166400c39987d6805f000c0ab877b00c600bc01a93750db21e5437880f5281e049c8be814301aa030c4c0809c805f000c01f877b00c600bc06640638f76003a017c77b000606440318057005e) (ReplayFast.packedGroup 6 0x142c1e3818109d200d401790791fce40444898541021a019c81f82f72416075c01e85f8806b05fc04680030066002401a802520e900d60bf808d000600cc00b80150002245c004807b0a7a14e4294850b01de06042748603009a150417b803910b60fb42ec80352176404c7f48ff700ce221a01ac603019a019c01a8fc680734ebc31080a707aa00e43408050809b13a480380670199005e004800302fe023401980ef00ae00fc2a0907720ea027483c4009802e183c034800909d203240204047905e459405c40418006023401980490302008a00bc003011a00cc0248181002e008e011932f01c9005e00b8009000605fc046803301de015c0c080410442406a020c0ef00ae13a403282fd04423fbc08680ce802f00240bf808d000600cc28580ef078e06042748fe3005e181400b8015009642c42ed80350e3a42ca01ac4c7011602f200bd02d042e40e2004c08d000600cc0048017215900ce0248071087a024200bc049014e005c048806d00e2015c11090ec802f08844514009800605fc1f780ef00ae0024807822120390026001817f07de03bc02b860f00d20604274800907ee0bf40fd882f05ea056c08688928013000c0bf83ef01de015c10e90be80070054001817f006a0234037804b014e03841fc801729520022018c17f007e1502012c09f0a81002e8f480b4801300ac0024003811a002403880250122010c001800b011a002403880250122010c019803f1f0255340c0817f006e13a40188225204a3ff47be81d900ca043417e815b0f8e1f2c1dd87eb012a3eac9df849704fe4144305820080633f341098fda8017002c012804d011a00240388091008600fc7c0954d03020054106803104263f72018c04d098a0b5c1098f8b00824242005c025011a002403880910086000e001801500160012012c3f900130094004817f0002009448b807b0a7a14e4294850b014e184c02c8030804b05fc03d8529003e036c390850a803f007c0308024803f007c04b804d21a5007e02390d8802f005c00f8090808f0204873402580e6027405990ce802b014c0c0808502fe00dc01d808d006a0264055803f015a02a435080250e3e012c2f682f1014e031c324928100ea559c002801516062c4c5888b0504da2b6a00ac05d008e2af400a8b2080bb2b941578b28808f011c325805c815701bc39785ef018502a625680ec8133014c0bf81aa810b014c05380490be202a4037803080a70214053806f01c2037c018955b00a618d443188810e59001e00380990162031204ccf470156429a042c0270d424dc4069405380a6459a039c07321ae434404c90dc80e701cc872808521e501ce03f80af21d90006039800081130224000401980320002011c023000103be7a780008097012c00040ed9ee60002050c0a10001035606a80008037006c00040eb90de0002056c0ad0001009601280008107020c0004087810e0002074c8570001039e498800081cb227c00040e39bba0002070c8df0001037e6ed800081bb374400040dba2b2000206cd1af0001031e7538000817f466400040b7a2ee0002054d1bf0001029e2bf800081471604000408f8ab60002046c1cf000101be3c2800080770744000403783820002018c5a7000100462ae800080130fe42214003a2c20006004800101b600ec01b8009000601bc008808f0c5e1a3407787ed006202343c5408f800647f2037c177001100de004800301be04aa018c6a90e461a9a001c00911d600fc00481cd24ae000c018803501b20dbc06e8111017e0e642be80a30c9204ac04781b30e8500c600480c7040600c41d085a3014e175415080371e4d00c606382050742002401a806f120614d401882c71cb501be01a80d90012073492b80030c92038446180b701ba02a4a3f806e816f495c06e80b728fe044a051c0090ab2028a070c0091bf2028a063c23b001101be25180e48023002400088eb0075000e0018009002201ba039c4b50799016631886a10d3e014401c403f80b205b401f8dd080b300240b6870b2532027c20281ab1a2a161492a820a80ab02ac04b804d1ea500be85780572145004e009802f1dea01cc6f1402f815601846f540138026379a00acb1102062baa002c005018e2c9a002c0051612005402a8b44802b038458c8015005e2ad402c800881c300540178ab501c22b340028b0901c644ec481826715ed038e0178ab501c22b3400a8ae32a6e51fc113401581ce2d1a002c005002a2d12002c00901c62d1c0638b270f0a071c55a832b0009038e0708acd00120be494081c71632007455a868f01c5039e004893715ee1de459383192a69038e0e88b268187261406140e183820022051c1c301b1022e44680c0811315748bc4007a14a42dc0038f4880c7018c86b8f550146433a031c063000e022487240639eba02047b240139de2018c780400b8116004c00540d381a6438487b80b11ed9034e06990db01563d6a069c04d000e3da201fc70b0fc900ee01d803e8023004415780f280bf017c06940d980120364000805c81b3036c15780d881bb06f400440db839a0022069c48301a5035e34693be81ab4f3c7bf40d38d42009a050c5810142465c1f540a18b02474405091a6819f1f2405c404b80960f32066c603019302e47c180b4818f074400440c38e5e1cb406186aa818b01347a540a98152)) (q (ReplayFast.packedGroup 4 0x1c0098011011a49cc8cb801b017e017c06c4007800202340068007002702340688409110616fc960802700fa010c0504007806e023400080110cd602ec06580a301b6016c003818d005201c403b80130d3e483a003c01908ae028c00b806b04110006071802301d6000432087c1003d0006011808d00de00fc01d80150002009c314862f000e00949ee802d0cfe1aa2012c439162a0c9c58240238c6a0004a5b40218042004406e402180920b6452683e90db6007e037872e802f02dc041804f243e17042df80210971002e24a80da8013007c039400380c6015403180031eae01fc7af400380c6026c05890d08003000c0bf808d006603bc0208001122e005401180170016002402b8025211208b481340239f6a40cc05d8088802f000c04680330092060401184e9030205fc001808d006603bc02b8009001600c400b850b002a012c0179097201242542ed80670c0602d4418888f018100be017908f201600d42d485af0e3a426c05c82db098e011201ac0471fed00be30180b910be21948ce888f016a019c80685db0181005e7ef8fc51fc2019c066809c80170024001817f011a00cc0778057030213a400b802f20ee3f9480790ad217e150408680670c060bdc005402f82fe023400180330002005c48b8093001201ec29e80ef00ae) (q (ReplayFast.packedGroup 2 0x412406a80d70015000e01d80070002003c002800301c600343e0400580de023400e894b01c602fc00880870d361a34002802b014a2ca41568af8801f01bc000800f004e004605f80db011e2782006c01122ea039c34e80be800f001c000808d001a01bc05f808d01a222dc0018079001d001e000808d001a) (ReplayFast.packedGroup 1 0x100de03a400185ef231d000e000806f0c6a030a000c00100de000c010800500120c843964005800601bc01b808d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33947 : (runProg 6 (evenMask 217) (s33947,get4 s33947 0) p33947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h20 h24 h60 h64 h76 h80 h92 h103 h104 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33947 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z7312 u104 104),(R u1 Z3 1)⟩,⟨Z962,Z4463,Z962,Z962⟩,⟨Z1800,Z5234,Z1800,Z1800⟩,⟨(R u49 Z2577 49),Z6034,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z141,Z3767,(R (R Z7587 u64 64) u92 92),Z141⟩,⟨(R u24 Z1149 24),Z4651,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1967,Z5452,Z1967,Z1967⟩,⟨(R u120 Z2817 120),Z6416,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z380,(R Z4006 u8 8),(R (R Z7831 u64 64) u108 108),Z380⟩,⟨Z1370,(R Z4825 u8 8),Z1370,Z1370⟩,⟨Z2232,Z5566,Z2232,Z2232⟩,⟨(R u124 Z3030 124),(R Z6630 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4207,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1535 93),Z5095,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5746,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u120 Z3304 120),(R Z6951 u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,Z7390,(R u65 Z25 65)⟩,⟨(R u20 Z998 20),Z4514,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1829,Z5261,Z1829,Z1829⟩,⟨(R u113 Z2616 113),Z6092,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3824,(R Z7629 u64 64),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),Z4730,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5476,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u120 Z2877 120),(R Z6500 u92 92),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z466,(R Z4042 u8 8),Z466,Z466⟩,⟨(R Z1411 u92 92),(R Z4847 u8 8),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2299 45),Z5603,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3083 124),Z6680,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z724,Z4247,Z724,Z724⟩,⟨(R u93 Z1590 93),Z5116,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5800,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3333,Z7029,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R Z7517 u92 92),(R u1 Z45 1)⟩,⟨(R u29 Z1051 29),Z4546,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1860,Z5293,Z1860,Z1860⟩,⟨(R u113 Z2713 113),Z6216,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z287,Z3868,(R (R Z7715 u92 92) u108 108),Z287⟩,⟨(R u93 Z1286 93),(R Z4769 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2146,Z5512,Z2146,Z2146⟩,⟨Z2952,(R Z6538 u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z500 76),Z4142,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1487 93),(R Z4870 u8 8),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z5661,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3181 u64 64),Z6812,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4336,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5155,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z5868,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3418,(R Z7169 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,(R Z7543 u104 104),(R u1 Z100 1)⟩,⟨(R u24 Z1108 24),Z4572,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1917 109),Z5426,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2771 120),(R Z6376 u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z321 u8 8),(R Z3979 u8 8),(R (R Z7753 u64 64) u108 108),(R Z321 u8 8)⟩,⟨Z1329,(R Z4803 u8 8),Z1329,Z1329⟩,⟨(R Z2185 u108 108),Z5535,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2989,Z6580,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z542 76),Z4168,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1503 29),Z5060,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),Z5712,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3258,Z6850,Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4414,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z5211,Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z5996,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,Z7221,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R Z7325 u108 108),(R u1 Z9 1)⟩,⟨(R Z984 u84 84),Z4470,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1815,Z5240,Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6050,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3774,Z7599,(R u76 Z176 76)⟩,⟨(R u24 Z1155 24),Z4666,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1973 u104 104),Z5457,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6426,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4012 u8 8),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1382,(R Z4829 u8 8),Z1382,Z1382⟩,⟨(R Z2238 u108 108),Z5575,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3034 124),(R Z6643 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4212,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),Z5101,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z5756,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3317,(R Z6958 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R Z7493 u104 104),(R u65 Z29 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z4519,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1833,Z5267,Z1833,Z1833⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6115,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z247,Z3843,(R Z7692 u92 92),Z247⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z4753 u8 8),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2083,Z5489,Z2083,Z2083⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z6508 u92 92) u108 108),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4047 u8 8),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u20 Z1418 20),(R Z4852 u8 8),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2314 109),Z5615,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z6694,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4252,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1594 93),Z5131,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z5806,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,(R Z7084 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3692,Z7522,(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z4551,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1868 u108 108),Z5301,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2734,(R Z6250 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z291,Z3876,(R (R Z7726 u64 64) u92 92),Z291⟩,⟨(R u93 Z1299 93),(R Z4773 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,Z5519,Z2156,Z2156⟩,⟨(R Z2970 u60 60),Z6546,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z504,Z4147,Z504,Z504⟩,⟨(R u93 Z1491 93),(R Z4883 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z5670,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3205,(R (R Z6831 u92 92) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u80 Z818 80),Z4364,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1723,Z5163,Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z5962,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3427,Z7202,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R Z7547 u108 108),(R u1 Z104 1)⟩,⟨Z1127,Z4586,Z1127,Z1127⟩,⟨Z1931,Z5432,Z1931,Z1931⟩,⟨(R u120 Z2775 120),Z6384,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u103 Z333 103),(R Z3984 u8 8),(R Z7771 u104 104),(R u103 Z333 103)⟩,⟨Z1353,(R Z4808 u8 8),Z1353,Z1353⟩,⟨Z2189,Z5541,Z2189,Z2189⟩,⟨Z2999,Z6595,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z546 76),Z4182,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1507 29),Z5064,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z5719,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,(R (R Z6862 u64 64) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u20 Z894 20),Z4426,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1761,Z5217,Z1761,Z1761⟩,⟨(R u113 Z2550 113),(R Z6004 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3496,(R Z7245 u92 92),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R Z7347 u92 92),(R u1 Z16 1)⟩,⟨(R u24 (R u20 Z990 20) 24),Z4486,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1821,Z5246,Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6066,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3811,(R Z7607 u104 104),(R Z190 u84 84)⟩,⟨Z1164,Z4676,Z1164,Z1164⟩,⟨(R u103 Z2016 103),Z5463,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2828,Z6434,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z420 1),(R Z4021 u8 8),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1401,(R Z4836 u8 8),Z1401,Z1401⟩,⟨Z2243,Z5586,Z2243,Z2243⟩,⟨Z3041,Z6656,Z3041,Z3041⟩⟩,⟨⟨Z671,Z4220,Z671,Z671⟩,⟨(R u29 Z1565 29),Z5105,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z5772,Z2435,Z2435⟩,⟨Z3321,(R Z6987 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z7498,(R u65 Z34 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z4527,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1837,Z5272,Z1837,Z1837⟩,⟨(R u120 Z2666 120),Z6150,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z270 u8 8),Z3849,(R Z7700 u92 92),(R Z270 u8 8)⟩,⟨Z1254,(R Z4757 u8 8),Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z5497,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),(R Z6516 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4124,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1472 29),(R Z4858 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),Z5638,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6798 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z758 80),Z4325,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5138,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),Z5838,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3372,(R Z7088 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,Z7527,(R u65 Z69 65)⟩,⟨(R u93 Z1088 93),Z4555,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z1879 45),Z5312,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2754,Z6352,Z2754,Z2754⟩⟩,⟨⟨Z295,Z3881,(R Z7734 u108 108),Z295⟩,⟨Z1311,(R Z4778 u8 8),Z1311,Z1311⟩,⟨Z2161,Z5523,Z2161,Z2161⟩,⟨Z2978,Z6560,Z2978,Z2978⟩⟩,⟨⟨Z525,Z4152,Z525,Z525⟩,⟨(R u93 Z1495 93),(R Z4889 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z5688,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,(R (R Z6838 u64 64) u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4369,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1737,Z5178,Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z5980,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3452,(R Z7207 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z7559,(R u65 Z118 65)⟩,⟨Z1141,Z4595,Z1141,Z1141⟩,⟨Z1940,Z5437,Z1940,Z1940⟩,⟨Z2780,(R Z6398 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z340,(R Z3994 u8 8),Z7789,Z340⟩,⟨(R Z1357 u92 92),(R Z4814 u8 8),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2199,Z5546,Z2199,Z2199⟩,⟨Z3017,(R (R Z6602 u104 104) u108 108),Z3017,Z3017⟩⟩,⟨⟨Z554,Z4187,Z554,Z554⟩,⟨(R u93 Z1527 93),Z5071,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,Z5732,Z2382,Z2382⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6876,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4434,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1787 u39 39),Z5223,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2554 113),Z6010,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3519,(R Z7272 u108 108),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R Z7363 u108 108),(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z994 20) 24),Z4507,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1825,Z5253,Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z6078,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3820,(R (R Z7617 u64 64) u108 108),(R u1 Z207 1)⟩,⟨Z1191,Z4702,Z1191,Z1191⟩,⟨(R (R u103 Z2024 103) u104 104),Z5471,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z6448 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4027 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1407 u92 92),(R Z4840 u8 8),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2264 u12 12),Z5598,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3045,Z6667,Z3045,Z3045⟩⟩,⟨⟨Z696,Z4234,Z696,Z696⟩,⟨(R u29 Z1569 29),Z5110,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2457 u16 16),Z5781,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3326,(R Z7001 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R Z7513 u92 92),(R u1 Z40 1)⟩,⟨(R u20 Z1013 20),Z4534,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1844,Z5280,Z1844,Z1844⟩,⟨(R u49 Z2687 49),(R Z6190 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z282,Z3856,(R (R Z7707 u92 92) u104 104),Z282⟩,⟨(R u29 Z1266 29),(R Z4762 u8 8),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2133,Z5508,Z2133,Z2133⟩,⟨(R u113 Z2934 113),(R (R Z6531 u64 64) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4136,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1483 29),(R Z4863 u8 8),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),Z5653,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6807 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z806 80),Z4331,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5143,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2502 49),Z5852,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3385,(R Z7099 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z7537,Z88⟩,⟨(R u24 Z1098 24),Z4565,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 Z1905 109),Z5421,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2764 120),Z6366,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z299,Z3886,(R Z7742 u104 104),Z299⟩,⟨Z1322,(R Z4799 u8 8),Z1322,Z1322⟩,⟨Z2180,Z5530,Z2180,Z2180⟩,⟨(R u124 Z2985 124),(R Z6572 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z534 u12 12),Z4163,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1499 93),(R Z4897 u8 8),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),Z5707,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3234 u64 64),Z6842,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4380,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1752,Z5192,Z1752,Z1752⟩,⟨Z2522,Z5991,Z2522,Z2522⟩,⟨Z3458,(R Z7216 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R Z7582 u92 92),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),Z4604,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1949,Z5443,Z1949,Z1949⟩,⟨Z2805,(R Z6408 u92 92),Z2805,Z2805⟩⟩,⟨⟨(R u103 Z344 103),(R Z4000 u8 8),(R (R Z7807 u64 64) u104 104),(R u103 Z344 103)⟩,⟨Z1363,(R Z4819 u8 8),Z1363,Z1363⟩,⟨Z2212,Z5553,Z2212,Z2212⟩,⟨(R Z3023 u60 60),(R Z6610 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z564,Z4200,Z564,Z564⟩,⟨(R u93 Z1531 93),Z5090,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z5738,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u120 Z3299 120),Z6946,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z934,Z4447,Z934,Z934⟩,⟨(R u103 Z1796 103),Z5228,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2558 113),(R Z6026 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3555,Z7307,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R Z7313 u108 108),(R u1 Z4 1)⟩,⟨Z979,Z4465,Z979,Z979⟩,⟨(R u103 Z1808 103),Z5236,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),Z6036,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3769,(R Z7590 u108 108),(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 Z1151 24),Z4652,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1969,Z5453,Z1969,Z1969⟩,⟨(R u120 Z2818 120),(R Z6418 u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4007 u8 8),(R (R Z7832 u64 64) u108 108),(R u80 Z381 80)⟩,⟨Z1376,(R Z4826 u8 8),Z1376,Z1376⟩,⟨Z2235,Z5567,Z2235,Z2235⟩,⟨(R u124 Z3031 124),(R Z6632 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4208,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1536 93),Z5096,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2411 109),Z5752,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u120 Z3305 120),(R Z6952 u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3637,(R Z7490 u92 92),(R u65 Z26 65)⟩,⟨(R u20 Z999 20),Z4515,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1830,Z5262,Z1830,Z1830⟩,⟨(R u113 Z2617 113),Z6095,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3825,(R Z7688 u92 92),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),Z4731,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2029 103),Z5479,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R (R Z6502 u92 92) u104 104),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z476,(R Z4043 u8 8),Z476,Z476⟩,⟨Z1412,(R Z4848 u8 8),Z1412,Z1412⟩,⟨(R u45 Z2305 45),Z5606,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3089 124),Z6682,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4248,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1591 93),Z5122,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2471 80),Z5801,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3337,Z7039,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R Z7519 u92 92),(R u65 Z62 65)⟩,⟨(R u29 Z1057 29),Z4547,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5296,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2719 113),Z6224,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z288,Z3873,(R (R (R Z7717 u64 64) u92 92) u108 108),Z288⟩,⟨(R u93 Z1287 93),(R Z4770 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,Z5514,Z2150,Z2150⟩,⟨Z2965,(R Z6540 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z501 76),Z4143,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1488 93),(R Z4871 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z5662,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3182 u64 64),Z6813,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4341,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5156,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R Z5951 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3420,Z7174,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3729,(R Z7544 u104 104),(R u1 Z101 1)⟩,⟨(R u24 Z1111 24),Z4582,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1924,Z5429,Z1924,Z1924⟩,⟨(R u120 Z2772 120),Z6378,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z3980 u8 8),Z7761,(R (R Z323 u8 8) u39 39)⟩,⟨Z1330,(R Z4804 u8 8),Z1330,Z1330⟩,⟨(R Z2186 u108 108),Z5536,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2990,Z6582,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z543 76),Z4170,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1504 29),Z5061,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z5715,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3259,(R Z6855 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4420,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1757,Z5212,Z1757,Z1757⟩,⟨(R u49 Z2530 49),(R Z5998 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,(R Z7239 u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,Z7326,(R u1 Z11 1)⟩,⟨(R Z985 u84 84),Z4474,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1818,Z5241,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6052,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3794,(R Z7604 u64 64),(R u76 Z178 76)⟩,⟨(R u24 Z1158 24),Z4667,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1974 u104 104),Z5458,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2822 120),Z6428,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z406,(R Z4013 u8 8),Z406,Z406⟩,⟨Z1383,(R Z4831 u8 8),Z1383,Z1383⟩,⟨(R Z2239 u108 108),Z5576,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3035 124),(R (R Z6650 u64 64) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4215,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z5102,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5760,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3318,(R Z6963 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R Z7494 u108 108),(R u65 Z30 65)⟩,⟨(R u20 Z1003 20),Z4520,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1834,Z5268,Z1834,Z1834⟩,⟨(R u120 Z2660 120),Z6118,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z255,Z3845,(R (R Z7696 u64 64) u92 92),Z255⟩,⟨(R u24 Z1203 24),(R Z4754 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z2084 45),Z5492,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6510 u92 92),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4048 u8 8),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u20 Z1424 20),(R Z4853 u8 8),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2315 109),Z5616,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6707 u64 64),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4314,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1595 93),Z5133,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2493 49),Z5809,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3352,Z7085,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,(R Z7523 u104 104),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4552,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5302,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2743,Z6255,Z2743,Z2743⟩⟩,⟨⟨Z292,Z3878,(R (R Z7729 u64 64) u92 92),Z292⟩,⟨Z1304,(R Z4774 u8 8),Z1304,Z1304⟩,⟨Z2157,Z5520,Z2157,Z2157⟩,⟨(R u124 Z2973 124),Z6548,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z510,Z4148,Z510,Z510⟩,⟨(R u93 Z1492 93),(R Z4884 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z5673,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3206,(R (R Z6832 u92 92) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z819 80),Z4366,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1733,Z5164,Z1733,Z1733⟩,⟨(R u113 Z2513 113),Z5974,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3428,(R Z7204 u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R (R Z7551 u64 64) u108 108),(R u65 Z115 65)⟩,⟨Z1128,Z4587,Z1128,Z1128⟩,⟨Z1934,Z5433,Z1934,Z1934⟩,⟨(R u120 Z2776 120),Z6386,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z334,(R Z3990 u8 8),(R (R Z7775 u64 64) u104 104),Z334⟩,⟨(R Z1354 u92 92),(R Z4811 u8 8),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2193,Z5542,Z2193,Z2193⟩,⟨Z3011,(R Z6597 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u76 Z547 76),Z4183,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1508 29),Z5066,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z5720,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3291 124),(R Z6863 u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z908,Z4427,Z908,Z908⟩,⟨Z1762,Z5220,Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z6006,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3505,(R (R Z7247 u64 64) u92 92),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7350 u92 92),(R u1 Z18 1)⟩,⟨(R u20 Z991 20),Z4487,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1822,Z5247,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R Z6070 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3813,(R (R Z7611 u64 64) u104 104),Z194⟩,⟨Z1167,Z4686,Z1167,Z1167⟩,⟨(R u103 Z2020 103),Z5464,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2830 103),Z6436,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4022 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,(R Z4837 u8 8),Z1402,Z1402⟩,⟨Z2244,Z5591,Z2244,Z2244⟩,⟨Z3042,Z6658,Z3042,Z3042⟩⟩,⟨⟨(R Z693 u16 16),Z4226,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1566 29),Z5106,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2440,Z5773,Z2440,Z2440⟩,⟨Z3323,(R (R Z6991 u64 64) u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7499,Z35⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4529,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1838,Z5275,Z1838,Z1838⟩,⟨(R u124 Z2668 124),(R Z6168 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z276,Z3852,(R Z7702 u92 92),Z276⟩,⟨(R u29 Z1255 29),(R Z4758 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5498,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),(R Z6518 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z491,Z4130,Z491,Z491⟩,⟨(R u29 Z1475 29),(R Z4859 u8 8),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2319 109),Z5645,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6800,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z776,Z4326,Z776,Z776⟩,⟨(R u80 Z1648 80),Z5139,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2498 49),Z5841,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3375,Z7089,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R Z7531 u104 104),(R u65 Z70 65)⟩,⟨Z1091,Z4556,Z1091,Z1091⟩,⟨(R u45 Z1880 45),Z5418,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2757 u56 56),(R Z6358 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z296,Z3882,Z7735,Z296⟩,⟨Z1316,(R Z4779 u8 8),Z1316,Z1316⟩,⟨Z2170,Z5525,Z2170,Z2170⟩,⟨Z2979,Z6563,Z2979,Z2979⟩⟩,⟨⟨Z530,Z4155,Z530,Z530⟩,⟨(R u93 Z1496 93),(R Z4892 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z5691,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3211,Z6839,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z827 80),Z4374,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1749,Z5182,Z1749,Z1749⟩,⟨(R u113 Z2517 113),(R Z5986 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3454,(R Z7208 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R Z7578 u92 92),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),Z4596,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z5438,Z1943,Z1943⟩,⟨Z2785,(R Z6399 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u103 Z341 103),(R Z3995 u8 8),(R (R Z7797 u104 104) u108 108),(R u103 Z341 103)⟩,⟨Z1358,(R Z4815 u8 8),Z1358,Z1358⟩,⟨Z2205,Z5549,Z2205,Z2205⟩,⟨Z3018,(R (R Z6604 u104 104) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z555,Z4188,Z555,Z555⟩,⟨(R u93 Z1528 93),Z5072,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z5733,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3296 124),Z6887,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4442,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1788 u39 39),Z5224,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),Z6012,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3521,(R (R Z7277 u64 64) u108 108),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7364,(R u65 Z22 65)⟩,⟨(R u24 (R u20 Z995 20) 24),Z4510,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1826,Z5257,Z1826,Z1826⟩,⟨(R u113 Z2613 113),Z6080,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3821,Z7620,(R u1 Z213 1)⟩,⟨Z1193,Z4703,Z1193,Z1193⟩,⟨(R (R u103 Z2025 103) u104 104),Z5472,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u120 Z2867 120),(R Z6494 u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z455,(R Z4028 u8 8),Z455,Z455⟩,⟨(R Z1408 u92 92),(R Z4842 u8 8),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5599,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3051,(R Z6671 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u80 Z708 80),Z4235,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1580 93),Z5113,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5782,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3327,(R (R Z7009 u104 104) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R (R Z7514 u92 92) u104 104),(R u1 Z42 1)⟩,⟨Z1042,Z4535,Z1042,Z1042⟩,⟨Z1847,Z5283,Z1847,Z1847⟩,⟨(R u49 Z2688 49),(R Z6192 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z283,Z3857,(R (R Z7709 u92 92) u104 104),Z283⟩,⟨(R u29 Z1267 29),(R Z4763 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,Z5509,Z2136,Z2136⟩,⟨(R u113 Z2939 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z497 76),Z4138,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1484 93),(R Z4866 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z5654,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6808,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z807 80),Z4332,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5146,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2504 49),Z5855,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3390,(R Z7106 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R Z7538 u64 64),(R u1 Z90 1)⟩,⟨(R u24 Z1099 24),Z4566,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z1906 109),Z5422,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6368,Z2768,Z2768⟩⟩,⟨⟨Z300,Z3923,(R (R Z7747 u64 64) u104 104),Z300⟩,⟨Z1323,(R Z4800 u8 8),Z1323,Z1323⟩,⟨Z2182,Z5531,Z2182,Z2182⟩,⟨(R u124 Z2986 124),(R Z6574 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4164,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1500,(R Z4903 u8 8),Z1500,Z1500⟩,⟨(R u109 Z2356 109),Z5708,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3235 u64 64),(R Z6847 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4402,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1753,Z5208,Z1753,Z1753⟩,⟨(R u49 Z2523 49),Z5992,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3460,Z7217,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R Z7583 u92 92),(R u65 Z129 65)⟩,⟨Z1146,Z4615,Z1146,Z1146⟩,⟨Z1950,Z5444,Z1950,Z1950⟩,⟨(R (R Z2810 u39 39) u56 56),Z6410,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4002 u8 8),(R Z7810 u104 104),(R u103 Z345 103)⟩,⟨Z1366,(R Z4820 u8 8),Z1366,Z1366⟩,⟨Z2215,Z5554,Z2215,Z2215⟩,⟨(R u124 Z3026 124),(R (R Z6626 u64 64) u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4202,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1532 93),Z5091,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z5741,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z6948 u92 92),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z936,Z4450,Z936,Z936⟩,⟨(R u103 Z1797 103),Z5229,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2574,(R Z6027 u64 64),Z2574,Z2574⟩,⟨Z3559,(R Z7309 u92 92),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7314,(R u1 Z5 1)⟩,⟨Z980,Z4466,Z980,Z980⟩,⟨(R u103 Z1809 103),Z5237,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),Z6046,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3771,(R Z7596 u64 64),(R u76 Z172 76)⟩,⟨(R u24 Z1152 24),Z4654,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z1971 u104 104),Z5454,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6422 u108 108),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4008 u8 8),Z7835,(R u80 Z384 80)⟩,⟨Z1380,(R Z4827 u8 8),Z1380,Z1380⟩,⟨(R Z2236 u108 108),Z5570,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3032 124),(R Z6634 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4210,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,Z5097,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5754,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6953,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,Z7491,(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z4516,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1831,Z5263,Z1831,Z1831⟩,⟨Z2628,(R Z6099 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R (R Z7689 u92 92) u104 104),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),Z4732,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,Z5480,Z2041,Z2041⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6504 u92 92) u104 104),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z477,(R Z4044 u8 8),Z477,Z477⟩,⟨Z1414,(R Z4849 u8 8),Z1414,Z1414⟩,⟨(R u45 Z2312 45),Z5607,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6684,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4250,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1592 93),Z5126,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2477 80),Z5802,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3339,Z7054,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R Z7520 u92 92),(R u65 Z63 65)⟩,⟨Z1065,Z4548,Z1065,Z1065⟩,⟨(R (R Z1866 u104 104) u108 108),Z5297,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2720 113),Z6240,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z289,Z3874,(R (R Z7722 u64 64) u92 92),Z289⟩,⟨(R u93 Z1292 93),(R Z4771 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,Z5515,Z2151,Z2151⟩,⟨(R Z2967 u60 60),(R Z6542 u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z502,Z4144,Z502,Z502⟩,⟨(R u93 Z1489 93),(R Z4874 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z5666,Z2329,Z2329⟩,⟨Z3183,(R Z6817 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4343,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5158,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z5954,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3422,Z7175,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3730,(R (R Z7545 u64 64) u104 104),(R u1 Z102 1)⟩,⟨Z1114,Z4583,Z1114,Z1114⟩,⟨Z1925,Z5430,Z1925,Z1925⟩,⟨(R u120 Z2773 120),Z6380,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z329,(R Z3982 u8 8),(R (R Z7769 u104 104) u108 108),Z329⟩,⟨Z1332,(R Z4806 u8 8),Z1332,Z1332⟩,⟨Z2187,Z5537,Z2187,Z2187⟩,⟨Z2991,Z6584,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z544 76),Z4171,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1505 29),Z5062,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z5716,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3260,(R (R Z6856 u104 104) u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4422,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,Z5215,Z1759,Z1759⟩,⟨(R u49 Z2532 49),(R Z6000 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3467,(R (R Z7241 u92 92) u108 108),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z7327,(R u1 Z12 1)⟩,⟨(R Z986 u84 84),Z4476,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1819,Z5242,Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R Z6058 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3797,(R (R Z7605 u104 104) u108 108),(R u76 Z182 76)⟩,⟨Z1160,Z4671,Z1160,Z1160⟩,⟨Z1975,Z5459,Z1975,Z1975⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6430,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4015 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1386,(R Z4832 u8 8),Z1386,Z1386⟩,⟨(R Z2240 u108 108),Z5579,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3037,(R (R Z6651 u64 64) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4216,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z5103,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5768,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3319,(R Z6982 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,Z7495,(R u65 Z31 65)⟩,⟨(R u20 Z1004 20),Z4525,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1835,Z5270,Z1835,Z1835⟩,⟨(R u124 Z2662 124),(R Z6126 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z264,Z3847,(R (R Z7698 u92 92) u108 108),Z264⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z4755 u8 8),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u109 Z2110 109),Z5493,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z6512 u92 92),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u76 Z486 76),Z4122,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1468 29),(R Z4854 u8 8),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),Z5620,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z6726,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4318,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1604,Z5136,Z1604,Z1604⟩,⟨(R u49 Z2495 49),Z5810,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3357,Z7086,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R Z7524 u108 108),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z4553,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5305,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2751,Z6272,Z2751,Z2751⟩⟩,⟨⟨Z293,Z3879,(R (R Z7731 u64 64) u92 92),Z293⟩,⟨Z1307,(R Z4775 u8 8),Z1307,Z1307⟩,⟨Z2158,Z5521,Z2158,Z2158⟩,⟨(R u124 Z2975 124),Z6550,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z512,Z4150,Z512,Z512⟩,⟨(R u93 Z1493 93),(R Z4887 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z5675,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3207,(R Z6833 u92 92),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4367,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1735,Z5176,Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z5976,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3430,Z7205,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,Z7555,(R u65 Z116 65)⟩,⟨Z1131,Z4588,Z1131,Z1131⟩,⟨Z1936,Z5434,Z1936,Z1936⟩,⟨Z2777,Z6392,Z2777,Z2777⟩⟩,⟨⟨(R u103 Z335 103),(R Z3991 u8 8),(R Z7776 u108 108),(R u103 Z335 103)⟩,⟨(R Z1355 u92 92),(R Z4812 u8 8),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2197,Z5544,Z2197,Z2197⟩,⟨Z3012,(R Z6599 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u76 Z548 76),Z4184,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1509 29),Z5067,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),Z5723,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u120 Z3292 120),(R (R Z6868 u64 64) u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z926,Z4430,Z926,Z926⟩,⟨Z1763,Z5221,Z1763,Z1763⟩,⟨(R u113 Z2552 113),Z6007,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3506,(R Z7257 u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R (R Z7352 u64 64) u92 92),(R u65 Z19 65)⟩,⟨(R u20 Z992 20),Z4495,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1823,Z5249,Z1823,Z1823⟩,⟨(R u113 Z2604 113),(R Z6074 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3816,(R Z7612 u108 108),(R u1 Z195 1)⟩,⟨Z1174,Z4687,Z1174,Z1174⟩,⟨(R u103 Z2021 103),Z5466,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2831,Z6440,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z441 65),(R Z4023 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R Z4838 u8 8),Z1404,Z1404⟩,⟨Z2247,Z5592,Z2247,Z2247⟩,⟨Z3043,Z6660,Z3043,Z3043⟩⟩,⟨⟨(R Z694 u16 16),Z4227,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),Z5108,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2446,Z5774,Z2446,Z2446⟩,⟨Z3324,(R Z6994 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,(R Z7500 u64 64),(R u1 Z36 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z4531,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1840,Z5276,Z1840,Z1840⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6180,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z277,Z3854,(R (R Z7704 u64 64) u92 92),Z277⟩,⟨(R u29 Z1260 29),(R Z4759 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2122 109),Z5501,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),(R Z6524 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z492,Z4132,Z492,Z492⟩,⟨(R u29 Z1476 29),(R Z4861 u8 8),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2320 109),Z5646,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6801,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4328,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5141,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2499 49),Z5845,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3382,Z7091,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R Z7532 u108 108),(R u65 Z71 65)⟩,⟨Z1095,Z4563,Z1095,Z1095⟩,⟨(R Z1894 u39 39),Z5419,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2762 120),(R Z6360 u92 92),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z297,Z3883,(R Z7740 u64 64),Z297⟩,⟨Z1317,(R Z4782 u8 8),Z1317,Z1317⟩,⟨Z2171,Z5526,Z2171,Z2171⟩,⟨(R u124 Z2983 124),(R Z6567 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z531,Z4156,Z531,Z531⟩,⟨(R u93 Z1497 93),(R Z4893 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z5700,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3232 u64 64),(R Z6840 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z830,Z4377,Z830,Z830⟩,⟨Z1750,Z5185,Z1750,Z1750⟩,⟨(R u113 Z2519 113),(R Z5988 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3455,Z7209,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R Z7579 u92 92),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z4599,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1945,Z5441,Z1945,Z1945⟩,⟨Z2787,(R Z6400 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z342 103),(R Z3998 u8 8),(R (R Z7798 u104 104) u108 108),(R u103 Z342 103)⟩,⟨(R Z1359 u92 92),(R Z4816 u8 8),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2210,Z5550,Z2210,Z2210⟩,⟨(R Z3020 u60 60),(R Z6606 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z556,Z4194,Z556,Z556⟩,⟨(R u93 Z1529 93),Z5088,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),Z5736,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3297 124),(R Z6916 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4443,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1789,Z5225,Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z6014,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3531,(R Z7282 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R Z7377 u108 108),(R u65 Z23 65)⟩,⟨(R u24 (R u20 Z996 20) 24),Z4511,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1827,Z5258,Z1827,Z1827⟩,⟨(R u113 Z2614 113),Z6082,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3822,(R Z7622 u64 64),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),Z4706,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5474,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u120 Z2868 120),(R Z6496 u92 92),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z459,(R Z4031 u8 8),Z459,Z459⟩,⟨(R Z1409 u92 92),(R Z4843 u8 8),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5601,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 Z3079 124),(R Z6672 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4236,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1581 93),Z5114,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5788,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3328,(R (R Z7015 u64 64) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R (R Z7515 u92 92) u108 108),(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),Z4536,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z5284,Z1848,Z1848⟩,⟨(R u49 Z2693 49),Z6196,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z285,Z3861,(R (R (R Z7711 u64 64) u92 92) u104 104),Z285⟩,⟨Z1278,(R Z4766 u8 8),Z1278,Z1278⟩,⟨Z2139,Z5510,Z2139,Z2139⟩,⟨Z2942,Z6534,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z498 76),Z4139,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1485 93),(R Z4867 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z5656,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R Z6810 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4333,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5147,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z5856,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3413,(R (R Z7127 u64 64) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R (R Z7539 u104 104) u108 108),(R u1 Z92 1)⟩,⟨Z1105,Z4567,Z1105,Z1105⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5424,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2769,(R Z6370 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z314,Z3947,(R Z7748 u108 108),Z314⟩,⟨Z1327,(R Z4801 u8 8),Z1327,Z1327⟩,⟨(R Z2183 u108 108),Z5532,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2987 124),(R Z6576 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u76 Z539 76),Z4166,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1501 29),Z5058,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z5710,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,(R Z6848 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4403,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,Z5209,Z1754,Z1754⟩,⟨(R u49 Z2525 49),Z5994,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3462,(R Z7219 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R Z7585 u92 92),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),Z4619,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,Z5447,Z1956,Z1956⟩,⟨(R u120 Z2815 120),Z6412,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4003 u8 8),(R (R Z7822 u64 64) u108 108),(R u103 Z346 103)⟩,⟨Z1368,(R Z4821 u8 8),Z1368,Z1368⟩,⟨Z2229,Z5557,Z2229,Z2229⟩,⟨(R u124 Z3028 124),(R (R Z6627 u64 64) u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4203,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1533 93),Z5092,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2398 45),Z5742,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3302 124),Z6949,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u20 Z941 20),Z4451,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u103 Z1798 103),Z5230,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2575,(R Z6028 u64 64),Z2575,Z2575⟩,⟨Z3563,Z7310,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R Z7321 u92 92),(R u1 Z7 1)⟩,⟨(R Z983 u84 84),Z4467,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1810 103),Z5238,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2586 49),Z6048,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z174,Z3773,(R Z7598 u108 108),Z174⟩,⟨(R u24 Z1154 24),Z4655,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1972 u104 104),Z5455,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 Z2820 120),(R Z6424 u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4011 u8 8),Z7844,(R u80 Z390 80)⟩,⟨Z1381,(R Z4828 u8 8),Z1381,Z1381⟩,⟨(R Z2237 u108 108),Z5571,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3033 124),(R Z6636 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4211,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z5100,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z5755,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6954,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,Z7492,(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z4518,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1832,Z5266,Z1832,Z1832⟩,⟨(R (R Z2649 u56 56) u60 60),Z6113,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z244,Z3842,(R (R Z7690 u92 92) u108 108),Z244⟩,⟨Z1200,(R Z4751 u8 8),Z1200,Z1200⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5488,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z6506 u92 92) u108 108),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z478,(R Z4046 u8 8),Z478,Z478⟩,⟨(R u20 Z1415 20),(R Z4850 u8 8),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2313 109),Z5612,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6690,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4251,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),Z5127,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2482 u104 104) u108 108),Z5805,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3341,Z7082,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R (R Z7521 u64 64) u92 92),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z4550,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1867 u104 104),Z5298,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2731,Z6242,Z2731,Z2731⟩⟩,⟨⟨Z290,Z3875,(R Z7725 u92 92),Z290⟩,⟨(R u93 Z1293 93),(R Z4772 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,Z5516,Z2152,Z2152⟩,⟨(R Z2968 u60 60),(R Z6544 u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z503,Z4146,Z503,Z503⟩,⟨(R u93 Z1490 93),(R Z4875 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z5667,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3195,(R Z6829 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4351,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1712,Z5160,Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z5958,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3424,(R Z7177 u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3732,(R Z7546 u108 108),(R u1 Z103 1)⟩,⟨Z1120,Z4584,Z1120,Z1120⟩,⟨Z1927,Z5431,Z1927,Z1927⟩,⟨(R u120 Z2774 120),Z6382,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u103 Z330 103),(R Z3983 u8 8),(R Z7770 u104 104),(R u103 Z330 103)⟩,⟨Z1342,(R Z4807 u8 8),Z1342,Z1342⟩,⟨(R Z2188 u108 108),Z5540,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2997,Z6588,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z545 76),Z4172,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1506 29),Z5063,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),Z5718,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3261,(R Z6857 u104 104),Z3261,Z3261⟩⟩,⟨⟨Z883,Z4425,Z883,Z883⟩,⟨Z1760,Z5216,Z1760,Z1760⟩,⟨(R u113 Z2549 113),(R Z6002 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3495,(R Z7242 u92 92),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R (R Z7346 u92 92) u108 108),(R u1 Z14 1)⟩,⟨Z988,Z4478,Z988,Z988⟩,⟨Z1820,Z5245,Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z6062,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3799,(R Z7606 u104 104),(R u76 Z185 76)⟩,⟨Z1161,Z4675,Z1161,Z1161⟩,⟨(R Z1976 u104 104),Z5462,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2827 103),Z6432,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4016 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,(R Z4833 u8 8),Z1400,Z1400⟩,⟨Z2241,Z5580,Z2241,Z2241⟩,⟨Z3038,(R (R Z6652 u64 64) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4219,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5104,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),Z5769,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3320,(R (R Z6984 u92 92) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,Z7496,(R u65 Z32 65)⟩,⟨(R u20 Z1005 20),Z4526,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1836,Z5271,Z1836,Z1836⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6148,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z267,Z3848,(R Z7699 u92 92),Z267⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z4756 u8 8),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u109 Z2115 109),Z5494,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),(R Z6514 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z488 76),Z4123,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1471 29),(R Z4857 u8 8),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),Z5624,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6795 u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4322,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1606,Z5137,Z1606,Z1606⟩,⟨(R u49 Z2496 49),Z5816,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3359,(R Z7087 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,Z7525,(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z4554,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,Z5306,Z1871,Z1871⟩,⟨Z2752,Z6350,Z2752,Z2752⟩⟩,⟨⟨Z294,Z3880,(R Z7733 u104 104),Z294⟩,⟨Z1310,(R Z4777 u8 8),Z1310,Z1310⟩,⟨Z2159,Z5522,Z2159,Z2159⟩,⟨(R u124 Z2976 124),Z6552,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z524,Z4151,Z524,Z524⟩,⟨(R u93 Z1494 93),(R Z4888 u8 8),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z5679,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3208,(R Z6834 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4368,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1736,Z5177,Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z5978,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3451,Z7206,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R Z7556 u64 64),(R u65 Z117 65)⟩,⟨Z1140,Z4594,Z1140,Z1140⟩,⟨Z1937,Z5436,Z1937,Z1937⟩,⟨Z2778,Z6396,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z336 103),(R Z3992 u8 8),(R (R Z7781 u64 64) u108 108),(R u103 Z336 103)⟩,⟨(R Z1356 u92 92),(R Z4813 u8 8),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2198,Z5545,Z2198,Z2198⟩,⟨Z3016,(R Z6600 u64 64),Z3016,Z3016⟩⟩,⟨⟨Z551,Z4186,Z551,Z551⟩,⟨(R u29 Z1510 29),Z5068,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2381,Z5724,Z2381,Z2381⟩,⟨Z3294,(R Z6873 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z927,Z4432,Z927,Z927⟩,⟨Z1765,Z5222,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6008,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3508,Z7259,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R Z7354 u104 104),(R u65 Z20 65)⟩,⟨(R u20 Z993 20),Z4506,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1824,Z5251,Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z6076 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3817,(R Z7613 u108 108),(R u1 Z201 1)⟩,⟨Z1186,Z4691,Z1186,Z1186⟩,⟨(R u103 Z2022 103),Z5468,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2832 103),(R Z6447 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4024 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z4839 u8 8),Z1406,Z1406⟩,⟨Z2253,Z5593,Z2253,Z2253⟩,⟨Z3044,Z6664,Z3044,Z3044⟩⟩,⟨⟨(R Z695 u16 16),Z4231,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1568 29),Z5109,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2456 u64 64),Z5777,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3325,(R Z7000 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R Z7512 u92 92),(R u1 Z39 1)⟩,⟨(R u20 Z1009 20),Z4533,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1842,Z5278,Z1842,Z1842⟩,⟨(R u49 Z2682 49),Z6182,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z281,Z3855,(R (R (R Z7705 u92 92) u104 104) u108 108),Z281⟩,⟨(R u29 Z1261 29),(R Z4761 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2128 109),Z5502,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),(R (R Z6530 u64 64) u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z495,Z4134,Z495,Z495⟩,⟨(R u29 Z1477 29),(R Z4862 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z5652,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6805 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z805 80),Z4330,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5142,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2500 49),Z5846,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3384,Z7093,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z87,Z3716,Z7533,Z87⟩,⟨(R u24 Z1096 24),Z4564,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5420,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2763 120),Z6362,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z298,Z3885,(R (R Z7741 u104 104) u108 108),Z298⟩,⟨Z1321,(R Z4783 u8 8),Z1321,Z1321⟩,⟨Z2179,Z5527,Z2179,Z2179⟩,⟨(R u124 Z2984 124),(R Z6570 u104 104),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z533 u12 12),Z4162,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1498 93),(R Z4896 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),Z5701,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3233 u64 64),(R Z6841 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4378,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1751,Z5186,Z1751,Z1751⟩,⟨(R u113 Z2521 113),Z5990,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3456,(R Z7214 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R (R Z7581 u92 92) u108 108),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),Z4603,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1947,Z5442,Z1947,Z1947⟩,⟨Z2802,(R Z6406 u92 92),Z2802,Z2802⟩⟩,⟨⟨Z343,(R Z3999 u8 8),(R (R (R Z7802 u64 64) u104 104) u108 108),Z343⟩,⟨Z1360,(R Z4817 u8 8),Z1360,Z1360⟩,⟨Z2211,Z5552,Z2211,Z2211⟩,⟨(R Z3021 u60 60),(R Z6608 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z557,Z4197,Z557,Z557⟩,⟨(R u93 Z1530 93),Z5089,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z5737,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u120 Z3298 120),Z6918,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z933 u84 84),Z4446,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1791 u39 39),Z5226,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2557 113),Z6023,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,Z7285,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R (R Z7382 u64 64) u108 108),(R u65 Z24 65)⟩,⟨(R u20 Z997 20),Z4512,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1828,Z5259,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z6084,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,Z7625,(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),Z4707,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5475,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 Z2871 120),(R Z6498 u92 92),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z465,(R Z4032 u8 8),Z465,Z465⟩,⟨(R Z1410 u92 92),(R Z4844 u8 8),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2297 45),Z5602,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3080 124),Z6676,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z722,Z4246,Z722,Z722⟩,⟨(R u93 Z1583 93),Z5115,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5797,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3331,(R Z7017 u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z7516 u92 92),(R u1 Z44 1)⟩,⟨(R u29 Z1050 29),Z4545,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1854,Z5292,Z1854,Z1854⟩,⟨(R u113 Z2708 113),Z6212,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z286,Z3866,(R (R Z7712 u92 92) u108 108),Z286⟩,⟨(R u93 Z1281 93),(R Z4767 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2140,Z5511,Z2140,Z2140⟩,⟨Z2946,Z6536,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z499 76),Z4140,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1486 93),(R Z4869 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z5658,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3179 u64 64),(R Z6811 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4334,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5152,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z5862,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3417,Z7165,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3725,(R Z7540 u104 104),(R u1 Z99 1)⟩,⟨(R u24 Z1107 24),Z4568,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5425,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2770,(R Z6375 u108 108),Z2770,Z2770⟩⟩,⟨⟨Z317,(R Z3978 u8 8),(R Z7749 u108 108),Z317⟩,⟨Z1328,(R Z4802 u8 8),Z1328,Z1328⟩,⟨(R Z2184 u108 108),Z5533,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2988 124),Z6578,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4167,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1502 29),Z5059,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z5711,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3242,(R Z6849 u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4413,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,Z5210,Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z5995,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3463,(R Z7220 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3765,(R Z7586 u92 92),Z139⟩,⟨Z1148,Z4650,Z1148,Z1148⟩,⟨Z1957,Z5449,Z1957,Z1957⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6414,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z347,(R Z4004 u8 8),(R Z7825 u108 108),Z347⟩,⟨Z1369,(R Z4824 u8 8),Z1369,Z1369⟩,⟨Z2230,Z5558,Z2230,Z2230⟩,⟨(R u124 Z3029 124),(R (R Z6628 u64 64) u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4206,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1534 93),Z5093,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z5745,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3303 124),Z6950,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u20 Z942 20),Z4462,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1799,Z5233,Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z6032,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3566,Z7311,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33947 ok33947)
