import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s35525 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3309863) (lf 548869) (lf 548869)) (node (lf 11611234445) (lf 1080976073842098252) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147973) (lf 738675560435449868) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 118758262374436) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3375457) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025301) (lf 112161729380396) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579145) (lf 1130517866820010022) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574767) (lf 130856380121176) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 12885450816) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 139651667968076) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348809) (lf 1130531064315183192) (lf 53332287348809) (lf 53332287348809)) (lf 134705544077493)) (node (node (lf 123158188507292) (lf 783720904101576748) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559225) (lf 9371900847131911159852) (lf 12953559225) (lf 12953559225)) (node (lf 778327) (lf 6124994650483552600078) (lf 778327) (lf 778327)) (lf 2056435))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 136352529055830) (lf 131403384938639) (lf 131403384938639)) (node (lf 7969930299079227113608) (lf 882790748645785614) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584161865) (lf 130853024677926) (lf 7584161865) (lf 7584161865))) (node (node (lf 13758472331) (lf 3195253) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855654) (lf 131953073193006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 972878684984377400) (lf 14295916691) (lf 14295916691)) (lf 1144046262788374702)) (node (node (lf 30238650327047) (lf 16107462768) (lf 30238650327047) (lf 30238650327047)) (node (lf 9224227824150015983770) (lf 136355548954736) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1117015867454554312) (lf 1099009161364930670) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 140204444672243)) (node (node (lf 1026919682631049378) (lf 918841538044854318) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 1008906378532274230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 7969885230639977381902) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148555360443678942))) (node (node (node (lf 13221568645) (lf 3260743) (lf 13221568645) (lf 13221568645)) (node (lf 925761) (lf 95667980976156) (lf 925761) (lf 925761)) (node (lf 13758980293) (lf 1130531059751780372) (lf 13758980293) (lf 13758980293)) (node (lf 1958123) (lf 130854232637496) (lf 1958123) (lf 1958123))) (node (node (lf 25840603750407) (lf 3506557) (lf 25840603750407) (lf 25840603750407)) (node (lf 9076653869361651925158) (lf 109963377180726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 13153894427) (lf 134704470319301) (lf 134704470319301)) (lf 7986896947)) (node (node (lf 1302683) (lf 878296495806578716) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 9371765730346996776988) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 6789149491433807593480) (lf 2056403) (lf 2056403)) (lf 66528440393785)) (node (node (lf 319525) (lf 1144013272338382900) (lf 319525) (lf 319525)) (node (lf 6912925767) (lf 1135023662652112980) (lf 6912925767) (lf 6912925767)) (node (lf 1990885) (lf 114359142055956) (lf 1990885) (lf 1990885)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 100066161770526) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879407054918) (lf 1130494776941264932) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16174915757) (lf 8560226107782356140102) (lf 16174915757) (lf 16174915757))) (node (node (lf 1155209) (lf 13087522846) (lf 1155209) (lf 1155209)) (node (lf 106115288719541) (lf 138551351017536) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106587207) (lf 1130538759688732742) (lf 48934106587207) (lf 48934106587207)) (lf 112434676557187077582389300)) (node (node (lf 86441664369572064459407374) (lf 1144003926019784732) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 9150593952646429409308) (lf 8523341871) (lf 8523341871)) (node (lf 15101305045) (lf 7969930263337716285448) (lf 15101305045) (lf 15101305045)) (lf 136905775325369)) (node (node (lf 1400875) (lf 1135014321366990912) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 738675560167014408) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908965) (lf 7305658340891777351716) (lf 1908965) (lf 1908965)) (lf 3277079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 116554004594755) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 891797947766325260) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 8560118003799113007142) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3490145) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 131952938975276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948557) (lf 1130531060959739942) (lf 16174948557) (lf 16174948557)) (node (lf 8523735143) (lf 135255903092846) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136283283) (lf 13690830915) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548443) (lf 136353669906516) (lf 1548443) (lf 1548443)) (node (lf 66526963769429) (lf 1130538760896692312) (lf 66526963769429) (lf 66526963769429)) (lf 9150688575524852891828)) (node (node (lf 417827) (lf 900827139401121836) (lf 417827) (lf 417827)) (node (lf 581699) (lf 9372080991117006307372) (lf 581699) (lf 581699)) (node (lf 778271) (lf 82472901722126) (lf 778271) (lf 778271)) (lf 1711436586065756220))) (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260750) (lf 139651063988310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8560262142083443753096) (lf 1130517865209397262) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 107764488110136) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11610988677) (lf 3252619) (lf 11610988677) (lf 11610988677)) (node (lf 101717107957927) (lf 100067638165556) (lf 101717107957927) (lf 101717107957927)) (node (lf 46734814781461) (lf 1071957876786708536) (lf 46734814781461) (lf 46734814781461)) (lf 62129856913489)) (node (node (lf 10256777044238822162438) (lf 16643981379) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575901) (lf 139654620758136) (lf 4362575901) (lf 4362575901)) (node (lf 778323) (lf 1130538762775740532) (lf 778323) (lf 778323)) (lf 136905775440055)) (node (node (lf 1368103) (lf 1135014320159031342) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 9371954895824997842998) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 118756785979406) (lf 15101305049) (lf 15101305049)) (lf 9408965512754617893054))) (node (node (node (lf 13221666949) (lf 3375437) (lf 13221666949) (lf 13221666949)) (node (lf 92487031301390908245950482) (lf 109961632350236) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724033677) (lf 738675561106538518) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 7969885260326791331908) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 3408255) (lf 10671480971) (lf 10671480971)) (node (lf 9076653868811560468630) (lf 123157516910646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510599237781) (lf 936857579513495579) (lf 121510599237781) (lf 121510599237781)) (lf 16577880275)) (node (node (lf 33537050976269) (lf 878307490923020316) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091053) (lf 9371810766343270563868) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 91268592222216) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 66528305946681)) (node (node (lf 466983) (lf 100061330038838) (lf 466983) (lf 466983)) (node (lf 126457260597442) (lf 9372081013107238862932) (lf 126457260597442) (lf 126457260597442)) (node (lf 1892547) (lf 101165136543766) (lf 1892547) (lf 1892547)) (lf 3260681))) (node (node (node (lf 10134610055) (lf 3408215) (lf 10134610055) (lf 10134610055)) (node (lf 93089501971846011145191444) (lf 116558836432926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 1044925283906158628) (lf 1712209) (lf 1712209)) (node (lf 16980222125) (lf 118760544075846) (lf 16980222125) (lf 16980222125))) (node (node (lf 1543675923) (lf 11678277678) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897460) (lf 13422477384) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426915254295) (lf 16845946950) (lf 65426915254295) (lf 65426915254295)) (lf 136905641320629)) (node (node (lf 14966579343) (lf 878300893987373086) (lf 14966579343) (lf 14966579343)) (node (lf 12953575583) (lf 7822338308443889827870) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 118756383326216) (lf 14832804045) (lf 14832804045)) (lf 136904835801273)) (node (node (lf 11611234443) (lf 954873085252239432) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 1130511267736879112) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007269) (lf 91270471270436) (lf 2007269) (lf 2007269)) (lf 3440925)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 3154436111) (lf 1080980471888609364) (lf 3154436111) (lf 3154436111)) (node (lf 119311039013061) (lf 1130531059214909452) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781959) (lf 107763280150566) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143932939) (lf 3309923) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002857885867424645268) (lf 98967723868206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16175079633) (lf 1130538757541249062) (lf 16175079633) (lf 16175079633)) (lf 140203907735783)) (node (node (lf 117110136283269) (lf 14228676692) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564827) (lf 16107044950) (lf 1564827) (lf 1564827)) (node (lf 123709622493385) (lf 16846094424) (lf 123709622493385) (lf 123709622493385)) (lf 66528440377431)) (node (node (lf 1466531) (lf 954870334929666092) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 9371864819434403758126) (lf 1630403) (lf 1630403)) (node (lf 17114587295) (lf 90169483231246) (lf 17114587295) (lf 17114587295)) (lf 2089087))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 4362461229) (lf 1144046255204073539) (lf 4362461229) (lf 4362461229)) (node (lf 13758980235) (lf 1130534357884059662) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 7969930289725995352120) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13758734477) (lf 3506553) (lf 13758734477) (lf 13758734477)) (node (lf 101717107859607) (lf 116560312827956) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995510293) (lf 16845832248) (lf 51132995510293) (lf 51132995510293)) (lf 1657386792662138960)) (node (node (lf 86871553228934) (lf 16912449603) (lf 86871553228934) (lf 86871553228934)) (node (lf 8389107765) (lf 7379472334386467536924) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 16846340214) (lf 1810635) (lf 1810635)) (lf 9372063017957968363702)) (node (node (lf 127005875364007) (lf 918833285130903604) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 954868679890862144) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 90169885884436) (lf 942181) (lf 942181)) (lf 3219847))) (node (node (node (lf 1006706695) (lf 3490125) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 123155772080156) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 891797948437413910) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980467917) (lf 8560226106682844512324) (lf 16980467917) (lf 16980467917))) (node (node (lf 11745353871) (lf 3539327) (lf 11745353871) (lf 11745353871)) (node (lf 66524279136309) (lf 139650191573046) (lf 66524279136309) (lf 66524279136309)) (node (lf 134705007206597) (lf 1130522267014070342) (lf 134705007206597) (lf 134705007206597)) (lf 2007157)) (node (node (lf 10537312397) (lf 954848888547205148) (lf 10537312397) (lf 10537312397)) (node (lf 4362592311) (lf 8265060165114212745244) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 7674728314962298044424) (lf 8389402717) (lf 8389402717)) (lf 13872496543863466033208)) (node (node (lf 466981) (lf 1144021519950659638) (lf 466981) (lf 466981)) (node (lf 1646665) (lf 1144046255204073558) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 7969930271034297679894) (lf 1925283) (lf 1925283)) (lf 3244301))) (node (node (node (lf 13355901063) (lf 3178841) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740181) (lf 136350046027806) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 16845668388) (lf 6510223433) (lf 6510223433)) (node (lf 1135039063197843628) (lf 8560262142076933308496) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 14161191059) (lf 12080144436) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261812) (lf 138551887888456) (lf 136352328261812) (lf 136352328261812)) (node (lf 65426780905495) (lf 1130531063778312272) (lf 65426780905495) (lf 65426780905495)) (lf 139104933028053)) (node (node (lf 12953313437) (lf 918841536971112478) (lf 12953313437) (lf 12953313437)) (node (lf 17114325175) (lf 9372026940224896368670) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 7231790286609372577804) (lf 14832738461) (lf 14832738461)) (lf 9187586568371679461560)) (node (node (lf 8633859947400709554314) (lf 1135017065582231619) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 1044920334828765192) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 101166076067876) (lf 16443547813) (lf 16443547813)) (lf 3359007)))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 61026049810447) (lf 1135023667417153620) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595131529) (lf 747682759824424974) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 114360350015526) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270128132100) (lf 3359083) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65424767508503) (lf 112161863598126) (lf 65424767508503) (lf 65424767508503)) (node (lf 7718215763) (lf 891813891691561016) (lf 7718215763) (lf 7718215763)) (lf 140203773452463)) (node (node (lf 954862087049461892) (lf 1597526) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 131956428636256) (lf 2056371) (lf 2056371)) (node (lf 123159866671304) (lf 1130537662458789992) (lf 123159866671304) (lf 123159866671304)) (lf 69826975260759)) (node (node (lf 99517413499013) (lf 819750800632234030) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 8265096207105371308084) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 8560117990604973473806) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544365527102))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 7583834159) (lf 1144052854756982908) (lf 7583834159) (lf 7583834159)) (node (lf 12249052440094493458500) (lf 1130494775867523092) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1117020816129425608) (lf 9002983986652628320312) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7527046286980775231620) (lf 3391869) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968418983) (lf 136351522422836) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 1130522266879852612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16175145169)) (node (node (lf 1269787) (lf 17046683715) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 9371720694350722990108) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 6789140484234552836104) (lf 1827019) (lf 1827019)) (lf 1144050111280365750)) (node (node (lf 1035927981531652258) (lf 954870335466537012) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670170696942895236) (lf 9372026958916594040896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942147) (lf 7674728321559367811092) (lf 942147) (lf 942147)) (lf 3416479))) (node (node (node (lf 1543626759) (lf 3244369) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 139648446742556) (lf 1482805) (lf 1482805)) (node (lf 5436399631) (lf 10403102742) (lf 5436399631) (lf 5436399631)) (node (lf 16175112397) (lf 127556503011396) (lf 16175112397) (lf 16175112397))) (node (node (lf 9597722761) (lf 13087506460) (lf 9597722761) (lf 9597722761)) (node (lf 4362543157) (lf 12885606464) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834406036) (lf 1130534361642156102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727597867061)) (node (node (lf 10551816850382935736334) (lf 1080971123422527516) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 1116978477548617756) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 7674737322161552801800) (lf 6241820701) (lf 6241820701)) (lf 136905775554777)) (node (node (lf 7046733833) (lf 954868679756505152) (lf 7046733833) (lf 7046733833)) (node (lf 40136939708425) (lf 108862054031430) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 130851950936086) (lf 7852597349) (lf 7852597349)) (lf 3195157))) (node (node (node (lf 13490004103) (lf 3440987) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447573) (lf 98967589650476) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192781) (lf 1130511269750145062) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211051) (lf 130855843250256) (lf 7584211051) (lf 7584211051))) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 123158993305676) (lf 516147) (lf 516147)) (node (lf 1777753) (lf 13959913552) (lf 1777753) (lf 1777753)) (lf 136905641074869)) (node (node (lf 1581213) (lf 1134993975838007326) (lf 1581213) (lf 1581213)) (node (lf 9371810785588483047582) (lf 9298023798844391161900) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338135) (lf 7969930265536739541004) (lf 6510338135) (lf 6510338135)) (lf 1040507)) (node (node (lf 3020201997) (lf 954875276826345539) (lf 3020201997) (lf 3020201997)) (node (lf 57730333745161) (lf 10402988040) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 108862657576996) (lf 7047274567) (lf 7047274567)) (lf 3490079))))) (node (node (node (node (node (lf 548871) (lf 3326247) (lf 548871) (lf 548871)) (node (lf 12684992677) (lf 1135019264605519939) (lf 12684992677) (lf 12684992677)) (node (lf 110514274869385) (lf 747682759690207244) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 8781695104366632828964) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 3408225) (lf 5033271307) (lf 5033271307)) (node (lf 103915996881045) (lf 116559775957036) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 972868789379727398) (lf 14027432137) (lf 14027432137)) (node (lf 7584210991) (lf 134154915053656) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981059645083369476) (lf 13087801408) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564861) (lf 14227783764) (lf 1564861) (lf 1564861)) (node (lf 66526963769431) (lf 1130534362850115672) (lf 66526963769431) (lf 66526963769431)) (lf 9298276040563618513108)) (node (node (lf 303139) (lf 810742501865848876) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 1080958476085805100) (lf 106115624304824) (lf 106115624304824)) (node (lf 8523604055) (lf 6789077437138304417806) (lf 8523604055) (lf 8523604055)) (lf 2056427))) (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 855780147877691534) (lf 138546787303491) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8560226109437932765320) (lf 891797947900542990) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820872) (lf 7305793459875714990136) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112710479093899) (lf 3277173) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407855638) (lf 136351119769646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309182611) (lf 1130522266074546232) (lf 16309182611) (lf 16309182611)) (lf 1144046262788341934)) (node (node (lf 47830836371463) (lf 16107044931) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 1130537662861443182) (lf 778333) (lf 778333)) (lf 136905775538359)) (node (node (lf 1026915284114751620) (lf 107214061355054) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 1080963973643943990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401323098192) (lf 108861181181966) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 1148555360443678910))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 1369155863667130412) (lf 98966515908636) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 112713566560397) (lf 1071941933398343700) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925323) (lf 134152767569976) (lf 1925323) (lf 1925323))) (node (node (lf 2080497671) (lf 3539325) (lf 2080497671) (lf 2080497671)) (node (lf 9076653869361651925142) (lf 112162400469046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 13154607172) (lf 117112149942421) (lf 117112149942421)) (lf 16577896691)) (node (node (lf 1269907) (lf 783715955829489692) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 864776896133988380) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 7674593206973476683784) (lf 1728667) (lf 1728667)) (lf 66528440295513)) (node (node (lf 3825524773) (lf 1144021519816441908) (lf 3825524773) (lf 3825524773)) (node (lf 5839052807) (lf 9150593983432754987092) (lf 5839052807) (lf 5839052807)) (node (lf 1876163) (lf 134150351650836) (lf 1876163) (lf 1876163)) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864357) (lf 105563719991326) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322848423588385046542) (lf 828752501791981604) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16980418765) (lf 114362497499206) (lf 16980418765) (lf 16980418765))) (node (node (lf 1712269) (lf 11544059948) (lf 1712269) (lf 1712269)) (node (lf 136901614297269) (lf 139650862661696) (lf 136901614297269) (lf 136901614297269)) (node (lf 65426915254355) (lf 13288128539) (lf 65426915254355) (lf 65426915254355)) (lf 112434528969722038816768052)) (node (node (lf 10671546511) (lf 1144021518205829148) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 9371954881531346681884) (lf 8523341855) (lf 8523341855)) (node (lf 15101305037) (lf 8560226073697495678984) (lf 15101305037) (lf 15101305037)) (lf 136905641238745)) (node (node (lf 3154485291) (lf 1144021520621748288) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 1130493675550572552) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 7969741127546529169444) (lf 16443580645) (lf 16443580645)) (lf 3293463)))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 1106053) (lf 1106053)) (node (lf 3154468903) (lf 116561319477332) (lf 3154468903) (lf 3154468903)) (node (lf 128107668906183) (lf 1130512367516958732) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 9076626837863919976486) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759956) (lf 136350985551916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353737) (lf 1071947981182058534) (lf 132506252353737) (lf 132506252353737)) (lf 8523735087)) (node (node (lf 99516339626117) (lf 13691805772) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 138552693194836) (lf 2056381) (lf 2056381)) (node (lf 66526426865737) (lf 14496235547) (lf 66526426865737) (lf 66526426865737)) (lf 9298262528114529304756)) (node (node (lf 1351843) (lf 918828892922937388) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 819750795464851502) (lf 614467) (lf 614467)) (node (lf 8523603999) (lf 6789140487533087719438) (lf 8523603999) (lf 8523603999)) (lf 14020088513050675216444))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664227982) (lf 1135039058432458864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 630859) (lf 1044920335231418382) (lf 630859) (lf 630859)) (node (lf 136905372803301) (lf 7674737348549831868472) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13758472325) (lf 3309943) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669491) (lf 105565196386356) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610181) (lf 1130534360702631992) (lf 64327403610181) (lf 64327403610181)) (lf 7584211049)) (node (node (lf 100615985488019) (lf 16644595832) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 139654889193596) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 16375832692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204310421687)) (node (node (lf 3691372583) (lf 1144009973803499566) (lf 3691372583) (lf 3691372583)) (node (lf 112713432342661) (lf 7527172407557188288576) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305041) (lf 127552879132686) (lf 15101305041) (lf 15101305041)) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 112160655638556) (lf 12282405043) (lf 12282405043)) (node (lf 14832738501) (lf 747682760361295894) (lf 14832738501) (lf 14832738501)) (node (lf 16980517099) (lf 8560181070686570725444) (lf 16980517099) (lf 16980517099))) (node (node (lf 11745222795) (lf 3441023) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 131953610063926) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 936857584546742342) (lf 134704738771141) (lf 134704738771141)) (lf 16577880243)) (node (node (lf 10478164980977407000588) (lf 900827138327379996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091037) (lf 7527172387765978988572) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 8560117987306438590472) (lf 1810525) (lf 1810525)) (lf 66527500640313)) (node (node (lf 319497) (lf 107214598225974) (lf 319497) (lf 319497)) (node (lf 109964519030918) (lf 1117015860944044118) (lf 109964519030918) (lf 109964519030918)) (node (lf 1892515) (lf 107762206408726) (lf 1892515) (lf 1892515)) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593337380) (lf 10603905054) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 1071946881670430756) (lf 5436448841) (lf 5436448841)) (node (lf 1135039063198040268) (lf 127556637229126) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 3422740499) (lf 11677491246) (lf 3422740499) (lf 3422740499)) (node (lf 1116998273120780468) (lf 123158724870216) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 65426781003847) (lf 972891876976427088) (lf 65426781003847) (lf 65426781003847)) (lf 139104664576213)) (node (node (lf 14966841503) (lf 878307491057238046) (lf 14966841503) (lf 14966841503)) (node (lf 17114341567) (lf 1144001175227121694) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 127552476479496) (lf 16980353237) (lf 16980353237)) (lf 1121531563521933528)) (node (node (lf 15772000427) (lf 109962102227016) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 1130512367248523272) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876165) (lf 7305739405685070168100) (lf 1876165) (lf 1876165)) (lf 3473693)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 1117009263874179139) (lf 7449468967) (lf 7449468967)) (node (lf 128107132035269) (lf 1071941932861472780) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 8560181054193896308774) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888517) (lf 3342691) (lf 24740957888517) (lf 24740957888517)) (node (lf 1499191) (lf 100067235512366) (lf 1499191) (lf 1499191)) (node (lf 1080987069898653896) (lf 11141341222) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507192058031)) (node (node (lf 810733704834072708) (lf 704547) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056383) (lf 16643981398) (lf 2056383) (lf 2056383)) (node (lf 136904298930389) (lf 1071984265065775208) (lf 136904298930389) (lf 136904298930389)) (lf 69827109511255)) (node (node (lf 1351717) (lf 1080971124496269356) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 8855392014166615818286) (lf 1663171) (lf 1663171)) (node (lf 139653010940062) (lf 6789149494732342476814) (lf 139653010940062) (lf 139653010940062)) (lf 14093884496544902529118))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 7583686701) (lf 1135043458626453624) (lf 7583686701) (lf 7583686701)) (node (lf 1053954476615417994) (lf 16845488142) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9150666052579048063176) (lf 8560226100085774745656) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669479) (lf 12080300084) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 891820488761327684) (lf 64327135043605) (lf 64327135043605)) (lf 16175194345)) (node (node (lf 100066162565266) (lf 16913031292) (lf 100066162565266) (lf 100066162565266)) (node (lf 4094009373) (lf 774704903586414620) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 7305550239107557474312) (lf 2056413) (lf 2056413)) (lf 1144050661371822262)) (node (node (lf 127005338427527) (lf 918841538447507508) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747289221) (lf 9298113881832055013440) (lf 117111747289221) (lf 117111747289221)) (node (lf 827459) (lf 6789149498030877360148) (lf 827459) (lf 827459)) (lf 3260675))) (node (node (node (lf 1543577607) (lf 3359055) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 131951865233436) (lf 16308953267) (lf 16308953267)) (node (lf 7449747531) (lf 1130512368188047382) (lf 7449747531) (lf 7449747531)) (node (lf 16980467885) (lf 114362363281476) (lf 16980467885) (lf 16980467885))) (node (node (lf 96217938911371) (lf 1597475) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362543159) (lf 109964048269376) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 1044943975603830854) (lf 121510330671253) (lf 121510330671253)) (lf 68727597867123)) (node (node (lf 14832345237) (lf 954870333855924252) (lf 14832345237) (lf 14832345237)) (node (lf 4362592303) (lf 9298077833243826683932) (lf 4362592303) (lf 4362592303)) (node (lf 6510321693) (lf 7969876220142187741192) (lf 6510321693) (lf 6510321693)) (lf 13872496543862660726840)) (node (node (lf 303113) (lf 900827140743299136) (lf 303113) (lf 303113)) (node (lf 44535120453701) (lf 9372026976508780085344) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 114359276273686) (lf 1990851) (lf 1990851)) (lf 3162383))) (node (node (node (lf 13356032135) (lf 3277145) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025331) (lf 138549069316126) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965257) (lf 828753601303609382) (lf 7583965257) (lf 7583965257)) (node (lf 1135035764260307116) (lf 9076770976141740277840) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 12013723795) (lf 13087703092) (lf 12013723795) (lf 12013723795)) (node (lf 516157) (lf 139651399532616) (lf 516157) (lf 516157)) (node (lf 103367511432038939215151174) (lf 1071971070926241872) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139104933028021)) (node (node (lf 15100797085) (lf 954849988058832926) (lf 15100797085) (lf 15100797085)) (node (lf 12819226783) (lf 9297969755648862617644) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 82472767504396) (lf 16980353181) (lf 16980353181)) (lf 1121531562716496056)) (node (node (lf 1417261) (lf 1135017070347386952) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 1130531058946473992) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 8560172045895129923620) (lf 15369543845) (lf 15369543845)) (lf 3408159)))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 1144030866671910996) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 1130494775464869902) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642341) (lf 8560262118987189125158) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887797121271134789636) (lf 3285391) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 65424633258007) (lf 116559910174766) (lf 65424633258007) (lf 65424633258007)) (node (lf 5704933395) (lf 1130512370469748792) (lf 5704933395) (lf 5704933395)) (lf 1144046262788374758)) (node (node (lf 954862087519248516) (lf 15033172003) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1400987) (lf 136354475212896) (lf 1400987) (lf 1400987)) (node (lf 136354476007636) (lf 1130538761970434152) (lf 136354476007636) (lf 136354476007636)) (lf 69826975031351)) (node (node (lf 125906229502117) (lf 878307492130979886) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 9150593965840568942644) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 9076626824669780443150) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 115457101795695841518534718))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 532525) (lf 1144052856904466556) (lf 532525) (lf 532525)) (node (lf 100344237589254090412032012) (lf 828747553519894548) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117024664621465800) (lf 118759604551736) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 138550545711156) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 1044942876092203076) (lf 119311307530437) (lf 119311307530437)) (lf 132507124957392)) (node (node (lf 237595) (lf 17047249022) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 783712102841171996) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 7969732104954111623176) (lf 2056415) (lf 2056415)) (lf 2039929)) (node (node (lf 1035923583015338118) (lf 98961818411060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172895966150788) (lf 954873077937373256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 7674737328758622568468) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3449251))) (node (node (node (lf 4764852231) (lf 3293521) (lf 4764852231) (lf 4764852231)) (node (lf 31339638579221) (lf 94568603549726) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449747471) (lf 10067337238) (lf 7449747471) (lf 7449747471)) (node (lf 16175112365) (lf 130855037943876) (lf 16175112365) (lf 16175112365))) (node (node (lf 1171597) (lf 10603487262) (lf 1171597) (lf 1171597)) (node (lf 66524816023605) (lf 123158187999296) (lf 66524816023605) (lf 66524816023605)) (node (lf 9002984002601856041108) (lf 1098987171132375110) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528306044981)) (node (node (lf 10551960965571011592206) (lf 1116999920441557020) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 1134992876326535196) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 7969885227341442498568) (lf 8389369933) (lf 8389369933)) (lf 136905775554745)) (node (node (lf 466953) (lf 105558888177728) (lf 466953) (lf 466953)) (node (lf 48933703852103) (lf 130852286586990) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258181) (lf 134150485868566) (lf 7047258181) (lf 7047258181)) (lf 3277077))) (node (node (node (lf 13490004101) (lf 3490139) (lf 13490004101) (lf 13490004101)) (node (lf 134702859493557) (lf 100067101294636) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192777) (lf 891803996086911014) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929839) (lf 134154378182736) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 29139004465171) (lf 13087719478) (lf 29139004465171) (lf 29139004465171)) (node (lf 516123) (lf 131955086458956) (lf 516123) (lf 516123)) (node (lf 53332287348821) (lf 13959651408) (lf 53332287348821) (lf 53332287348821)) (lf 139104664461525)) (node (node (lf 1843357) (lf 1135014319085289502) (lf 1843357) (lf 1843357)) (node (lf 1581121) (lf 9371810775139363586092) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 114358605185036) (lf 794719) (lf 794719)) (lf 1007723)) (node (node (lf 11068316684945203691532) (lf 954875284275494988) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135754527527676485877828) (lf 16845438984) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986864231) (lf 114360215797796) (lf 7986864231) (lf 7986864231)) (lf 3522847))))) (node (node (node (node (node (lf 155659) (lf 3457325) (lf 155659) (lf 155659)) (node (lf 11611185293) (lf 1135019269370642508) (lf 11611185293) (lf 11611185293)) (node (lf 119311039013063) (lf 1130494775330652172) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577798375) (lf 127554355527716) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 3440993) (lf 11476770955) (lf 11476770955)) (node (lf 134702322458773) (lf 11543429164) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353741) (lf 1130522264866586662) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735147) (lf 135254426697816) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516339626131) (lf 13422362691) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548467) (lf 123159530176596) (lf 1548467) (lf 1548467)) (node (lf 66526426882121) (lf 1130537661385048152) (lf 66526426882121) (lf 66526426882121)) (lf 9298276040563618513076)) (node (node (lf 319523) (lf 878300894926897196) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 1135001672419557420) (lf 1597507) (lf 1597507)) (node (lf 6376054815) (lf 7305586271203111387150) (lf 6376054815) (lf 6376054815)) (lf 2072701))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260774) (lf 138551552344150) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8560262138234951729288) (lf 1130512367651176462) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 7674728341350577111096) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552835723) (lf 3162487) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104703966975552176150) (lf 138550143057966) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1089987672217763986) (lf 1044936279022436408) (lf 1089987672217763986) (lf 1089987672217763986)) (lf 1144045712696983726)) (node (node (lf 47832447049751) (lf 16107724912) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 139654083887216) (lf 4362575925) (lf 4362575925)) (node (lf 761939) (lf 1130538762373087342) (lf 761939) (lf 761939)) (lf 140204444672231)) (node (node (lf 1026919682161262724) (lf 1116988376039227438) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 1144014369366655030) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321433) (lf 114358739402766) (lf 15101321433) (lf 15101321433)) (lf 1148555360443547838))) (node (node (node (lf 13221601413) (lf 3424585) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 100066027552796) (lf 1466419) (lf 1466419)) (node (lf 13758980237) (lf 1130534358286712852) (lf 13758980237) (lf 13758980237)) (node (lf 1925291) (lf 135252279214136) (lf 1925291) (lf 1925291))) (node (node (lf 3154370575) (lf 3359103) (lf 3154370575) (lf 3154370575)) (node (lf 9076626847213796245654) (lf 116560447045686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319253) (lf 13154345028) (lf 134704470319253) (lf 134704470319253)) (lf 16443662547)) (node (node (lf 1269899) (lf 878297595318222876) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 8265006121918684200988) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 7969741112153366380552) (lf 2056395) (lf 2056395)) (lf 66528440164409)) (node (node (lf 2617548809) (lf 918834384642531382) (lf 2617548809) (lf 2617548809)) (node (lf 98531217821732469624815622) (lf 9298167936022699835476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 6789149499130388987926) (lf 1925351) (lf 1925351)) (lf 3211529))) (node (node (node (lf 11208302727) (lf 3539285) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864341) (lf 109961766567966) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407054862) (lf 891802896575283236) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16980418733) (lf 8560262136579375169606) (lf 16980418733) (lf 16980418733))) (node (node (lf 1712265) (lf 11543273516) (lf 1712265) (lf 1712265)) (node (lf 136902151184567) (lf 112163608428616) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426915254343) (lf 13288824902) (lf 65426915254343) (lf 65426915254343)) (lf 139104933028083)) (node (node (lf 12819095703) (lf 783713201077731358) (lf 12819095703) (lf 12819095703)) (node (lf 12953575607) (lf 8855256897381701435422) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 114358336749576) (lf 16980386013) (lf 16980386013)) (lf 136905641238713)) (node (node (lf 7181033515) (lf 918844280247222307) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 747682759421771784) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 8560036937906308562980) (lf 15638241477) (lf 15638241477)) (lf 3375389)))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 1138821) (lf 1138821)) (node (lf 3154468879) (lf 1008922877850550356) (lf 3154468879) (lf 3154468879)) (node (lf 119310502125705) (lf 936833944040112140) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 101166210285606) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 138550008840236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 1130534359494672422) (lf 15101206729) (lf 15101206729)) (lf 140203907735787)) (node (node (lf 117108525670533) (lf 14228414548) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564851) (lf 139652204838996) (lf 1564851) (lf 1564851)) (node (lf 66526963769417) (lf 14496784472) (lf 66526963769417) (lf 66526963769417)) (lf 9298276040562678857908)) (node (node (lf 1368227) (lf 918841537910636588) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 9371765740242601426990) (lf 680003) (lf 680003)) (node (lf 17114603743) (lf 7305649321597894688782) (lf 17114603743) (lf 17114603743)) (lf 1711436586065559612))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 1135039060579942512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7181279307) (lf 1130531059349127182) (lf 7181279307) (lf 7181279307)) (node (lf 132506789388489) (lf 8560181064089500958776) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11611119757) (lf 3424633) (lf 11611119757) (lf 11611119757)) (node (lf 105015777091735) (lf 109963242962996) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972254741) (lf 1130538758749208632) (lf 48933972254741) (lf 48933972254741)) (lf 7584211025)) (node (node (lf 100615985488007) (lf 16912449571) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 7084261378811794538524) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 16846323828) (lf 1827037) (lf 1827037)) (lf 140204310323383)) (node (node (lf 88859811120685952352403462) (lf 1144021519413788718) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377215173) (lf 8265060184905422045248) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101272273) (lf 130851414065166) (lf 15101272273) (lf 15101272273)) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 3440973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148170899) (lf 116558702215196) (lf 12148170899) (lf 12148170899)) (node (lf 121509793800333) (lf 828747553654112278) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175161549) (lf 108864805060676) (lf 16175161549) (lf 16175161549))) (node (node (lf 10671480967) (lf 3473791) (lf 10671480967) (lf 10671480967)) (node (lf 35737953558581) (lf 136351656640566) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311307415701) (lf 936857582399258694) (lf 119311307415701) (lf 119311307415701)) (lf 16309182643)) (node (node (lf 10478164998020038606868) (lf 918820090991370268) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9298023808193998979228) (lf 7822338307344378200092) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321749) (lf 101164197019656) (lf 6510321749) (lf 6510321749)) (lf 13872496543863466164312)) (node (node (lf 860199) (lf 1116999922186387510) (lf 860199) (lf 860199)) (node (lf 1035937878814244998) (lf 1144037459110920278) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990891) (lf 7674737329858134196246) (lf 1990891) (lf 1990891)) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337364) (lf 123155906297886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 1107975678689460260) (lf 6510223437) (lf 6510223437)) (node (lf 1135039063198040236) (lf 130855172161606) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 10134659219) (lf 13087653934) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475188) (lf 131954818023496) (lf 136351858475188) (lf 136351858475188)) (node (lf 47834326425623) (lf 1130522267685158992) (lf 47834326425623) (lf 47834326425623)) (lf 139104664576181)) (node (node (lf 8191210140077751713934) (lf 900806791725080606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 8855446048566051340318) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 130851011411976) (lf 14832803997) (lf 14832803997)) (lf 1121531563521933496)) (node (node (lf 11745452171) (lf 109964249710664) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 1130517864806744072) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876133) (lf 8560118002699601379364) (lf 1876133) (lf 1876133)) (lf 3490077)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 7449468943) (lf 1117009268907638868) (lf 7449468943) (lf 7449468943)) (node (lf 128107668906181) (lf 698140415144149006) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 108862791794726) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932933) (lf 3211625) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339772698647) (lf 105564793733166) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 16845684774) (lf 1728595) (lf 1728595)) (lf 140203907735727)) (node (node (lf 954848892909928580) (lf 1335382) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466539) (lf 16912449622) (lf 1466539) (lf 1466539)) (node (lf 136903762026697) (lf 1130534363923857512) (lf 136903762026697) (lf 136903762026697)) (lf 69827109511223)) (node (node (lf 3557138469) (lf 1135014320024813612) (lf 3557138469) (lf 3557138469)) (node (lf 1728707) (lf 1135002771931185198) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 9076545759876487626766) (lf 1843297) (lf 1843297)) (lf 14093884496544902529086))) (node (node (node (lf 2483200005) (lf 3260741) (lf 2483200005) (lf 2483200005)) (node (lf 532527) (lf 1144050653250650179) (lf 532527) (lf 532527)) (node (lf 1679437) (lf 698140415546802196) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465828) (lf 8781587028970692018232) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669463) (lf 123157382692916) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632900) (lf 1130512371275055172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16175194321)) (node (node (lf 100065692762246) (lf 17046683683) (lf 100065692762246) (lf 100065692762246)) (node (lf 8389107757) (lf 9150359765465805717532) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 82472499068936) (lf 1810587) (lf 1810587)) (lf 1117028513516142774)) (node (node (lf 127005875298439) (lf 954862087988478004) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172896167502018) (lf 1135012667535835200) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827427) (lf 8560117993903508357140) (lf 827427) (lf 827427)) (lf 3293443))) (node (node (node (lf 2617319431) (lf 3457359) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 136349911810076) (lf 16308920467) (lf 16308920467)) (node (lf 5436432399) (lf 1044920335768289302) (lf 5436432399) (lf 5436432399)) (node (lf 15772262573) (lf 8560262135479863541828) (lf 15772262573) (lf 15772262573))) (node (node (lf 96217938911367) (lf 10940022812) (lf 96217938911367) (lf 96217938911367)) (node (lf 66524816023607) (lf 112163071557696) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406084) (lf 1130531063107223622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528306159669)) (node (node (lf 8117414155484147122316) (lf 107212853395484) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 9298113862040845713436) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 8560172030501967134728) (lf 6241820749) (lf 6241820749)) (lf 13872496542763149099064)) (node (node (lf 860197) (lf 918839882200670272) (lf 860197) (lf 860197)) (node (lf 48933166964805) (lf 9298276029010826690656) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 118757322850326) (lf 1990819) (lf 1990819)) (lf 3211535))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517816152213) (lf 139648580960286) (lf 99517816152213) (lf 99517816152213)) (node (lf 7584096337) (lf 1130504672680280102) (lf 7584096337) (lf 7584096337)) (node (lf 1135039062795190444) (lf 118761215164496) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 14161207443) (lf 12214255651) (lf 14161207443) (lf 14161207443)) (node (lf 499739) (lf 116561923440716) (lf 499739) (lf 499739)) (node (lf 103366625961301253300994070) (lf 1130534362313244752) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 136905641205973)) (node (node (lf 1581215) (lf 107212987613214) (lf 1581215) (lf 1581215)) (node (lf 17114325167) (lf 9371765739143089799212) (lf 17114325167) (lf 17114325167)) (node (lf 9298167940976408625308) (lf 101164465455116) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1121530463204868280)) (node (node (lf 3020251173) (lf 1144024264971190339) (lf 3020251173) (lf 3020251173)) (node (lf 48933703852041) (lf 1130534357481406472) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 107763145932836) (lf 1892455) (lf 1892455)) (lf 3440927)))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 131948912230467) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906121) (lf 828747553117241358) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 118758396592166) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10537246859) (lf 3457393) (lf 10537246859) (lf 10537246859)) (node (lf 65424633159703) (lf 11677646894) (lf 65424633159703) (lf 65424633159703)) (node (lf 102158438002440724053245970) (lf 936849887965347896) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 9372026984762366017710)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 138553498501216) (lf 2056363) (lf 2056363)) (node (lf 136354006204616) (lf 15570526312) (lf 136354006204616) (lf 136354006204616)) (lf 113039213253971786519593014)) (node (node (lf 125906229436549) (lf 900815593925050414) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412128261) (lf 9298167918430513791028) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348696) (lf 101164599672846) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204310388959))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (node (lf 925741) (lf 86871887822876) (lf 925741) (lf 925741)) (node (lf 12249052440094493458444) (lf 891797948303196180) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1117024664621449416) (lf 8781695115361749106744) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 25840603750411) (lf 3441021) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968320663) (lf 139650057355316) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771155) (lf 1130531062973005892) (lf 134704738771155) (lf 134704738771155)) (lf 7986913395)) (node (node (lf 253979) (lf 711654507528044572) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 8264952078723155656732) (lf 12953559197) (lf 12953559197)) (node (lf 1826971) (lf 8560027915313891016712) (lf 1826971) (lf 1826971)) (lf 66528440393833)) (node (node (lf 1035927981061849222) (lf 107214464008244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 9150539935839179931724) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 9002902902068126203924) (lf 1892581) (lf 1892581)) (lf 3482023))) (node (node (node (lf 4764917767) (lf 3342675) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864371) (lf 95668115193886) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449698319) (lf 16845553686) (lf 7449698319) (lf 7449698319)) (node (lf 16980517069) (lf 134153572876356) (lf 16980517069) (lf 16980517069))) (node (node (lf 1171593) (lf 10940039198) (lf 1171593) (lf 1171593)) (node (lf 8120639541) (lf 131954281152576) (lf 8120639541) (lf 8120639541)) (node (lf 9003002017000365523092) (lf 1130537660177088582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528305913909)) (node (node (lf 10551960982613777399830) (lf 1134992876326379548) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 1144000075715493916) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 8560181037701221892104) (lf 6241755165) (lf 6241755165)) (lf 136905775456473)) (node (node (lf 860217) (lf 107215269314624) (lf 860217) (lf 860217)) (node (lf 57729796874311) (lf 1130481580922486792) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 135249997512726) (lf 7852564549) (lf 7852564549)) (lf 3162391))) (node (node (node (lf 109960357789828) (lf 3539291) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973625493) (lf 105564659515436) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716473473078755400) (lf 1130512369261789222) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584211047) (lf 135253889826896) (lf 7584211047) (lf 7584211047))) (node (node (lf 46731190509587) (lf 12885426211) (lf 46731190509587) (lf 46731190509587)) (node (lf 1007679) (lf 136353133035596) (lf 1007679) (lf 1007679)) (node (lf 48934106603593) (lf 16846028880) (lf 48934106603593) (lf 48934106603593)) (lf 139104664461493)) (node (node (lf 15101075613) (lf 1144001175226966046) (lf 15101075613) (lf 15101075613)) (node (lf 1441187619047702584) (lf 7527172396562072010796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 118756651761676) (lf 8523620447) (lf 8523620447)) (lf 2072827)) (node (node (lf 95119232770189) (lf 112155958018115) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877768) (lf 698136016963354636) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927751) (lf 8560262117887677497380) (lf 7449927751) (lf 7449927751)) (lf 3309861))))) (node (node (node (node (node (lf 548883) (lf 3178801) (lf 548883) (lf 548883)) (node (lf 846771849111306380) (lf 1144026468625399884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035271) (lf 828747552983023628) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 130852890460196) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 123156845821996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206733) (lf 1044926383417786406) (lf 15101206733) (lf 15101206733)) (node (lf 7449960495) (lf 135255500439656) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108525670547) (lf 13423370312) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548459) (lf 131955623329876) (lf 1548459) (lf 1548459)) (node (lf 53332287332425) (lf 1108004265991782488) (lf 53332287332425) (lf 53332287332425)) (lf 9298276040563618382004)) (node (node (lf 352291) (lf 878307491996762156) (lf 352291) (lf 352291)) (node (lf 565315) (lf 9372062976718496792620) (lf 565315) (lf 565315)) (node (lf 1040479) (lf 9076473702282449567758) (lf 1040479) (lf 1040479)) (lf 1711436586065756252))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 1071952929991475342) (lf 139646433148995) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8560262142083443769480) (lf 936833944174329870) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 8560172056890246201400) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10537246853) (lf 3211639) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407757334) (lf 139649654702126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 1130531062167699512) (lf 1744981) (lf 1744981)) (lf 1974385)) (node (node (lf 10256632915856606773254) (lf 16643981347) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575917) (lf 138555109113976) (lf 4362575917) (lf 4362575917)) (node (lf 761931) (lf 16846274670) (lf 761931) (lf 761931)) (lf 140204444672183)) (node (node (lf 8412526040113556504708) (lf 1116999921649516590) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 9150593966940080570422) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321425) (lf 8781623034677966864398) (lf 15101321425) (lf 15101321425)) (lf 1148555359906676926))) (node (node (node (lf 11074183301) (lf 3539273) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 105563585773596) (lf 3691421747) (lf 3691421747)) (node (lf 14027432133) (lf 16845537300) (lf 14027432133) (lf 14027432133)) (node (lf 16040943819) (lf 7674737355146901635140) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961448981879698046982) (lf 3383707) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9076653869361651826838) (lf 12214517814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007239381) (lf 16845930564) (lf 134705007239381) (lf 134705007239381)) (lf 16443662515)) (node (node (lf 1286173) (lf 878300893853155356) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 9298023790048298139676) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 8560036922513145774088) (lf 1663131) (lf 1663131)) (lf 66528306077785)) (node (node (lf 7046750245) (lf 954863182198366262) (lf 7046750245) (lf 7046750245)) (node (lf 127007083520135) (lf 9372062998708729348180) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990887) (lf 91269531746326) (lf 1990887) (lf 1990887)) (lf 3227913))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 64324987297813) (lf 112160789856286) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879004368910) (lf 1130512369127571492) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15369609389) (lf 8781623065464292442182) (lf 15369609389) (lf 15369609389))) (node (node (lf 114358739894408) (lf 13087637548) (lf 114358739894408) (lf 114358739894408)) (node (lf 136902151184565) (lf 116561655005256) (lf 136902151184565) (lf 136902151184565)) (node (lf 48934106488855) (lf 13288562758) (lf 48934106488855) (lf 48934106488855)) (lf 136905641320661)) (node (node (lf 14966579351) (lf 878297595452440606) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 864777995645616158) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 8560262102494514708488) (lf 15101304989) (lf 15101304989)) (lf 136905641107641)) (node (node (lf 11745468587) (lf 918844288233209928) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 1130494775062216712) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 8781397866791225835556) (lf 15638241445) (lf 15638241445)) (lf 3391773)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 7449468971) (lf 1080980466318344259) (lf 7449468971) (lf 7449468971)) (node (lf 128106595147913) (lf 1044920335097200652) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 8560172046994641551398) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888523) (lf 3162467) (lf 24740957888523) (lf 24740957888523)) (node (lf 9002857884217955877012) (lf 139649520484396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16174948553) (lf 1130537658029604902) (lf 16174948553) (lf 16174948553)) (lf 132507192090799)) (node (node (lf 117110136348821) (lf 14227767363) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564843) (lf 15033172054) (lf 1564843) (lf 1564843)) (node (lf 12691900403601495457864) (lf 14496522328) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2023543)) (node (node (lf 1400995) (lf 954857684640227372) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 9371810776238875213870) (lf 1614019) (lf 1614019)) (node (lf 15101321375) (lf 8781388847497343172622) (lf 15101321375) (lf 15101321375)) (lf 1139548161054572732))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (node (lf 385069) (lf 1144046257687216240) (lf 385069) (lf 385069)) (node (lf 15772262603) (lf 1071941932995690510) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899593) (lf 108863999754296) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13758603405) (lf 3449251) (lf 13758603405) (lf 13758603405)) (node (lf 135802505339063) (lf 112162266251316) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327403610133) (lf 12349300792) (lf 64327403610133) (lf 64327403610133)) (lf 7584161873)) (node (node (lf 819742003734659206) (lf 16912769148) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074909) (lf 9297870667660967264284) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 16510050422) (lf 1810643) (lf 1810643)) (lf 1144050661371822310)) (node (node (lf 100617059360903) (lf 878307492533633076) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 9371864829330008408128) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714764496) (lf 6789140490831622602772) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195139))) (node (node (node (lf 1105927) (lf 3457357) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 10469687324) (lf 16308936883) (lf 16308936883)) (node (lf 13758931085) (lf 1130511268676403222) (lf 13758931085) (lf 13758931085)) (node (lf 16175161517) (lf 7969930296323065118788) (lf 16175161517) (lf 16175161517))) (node (node (lf 11745222791) (lf 3506559) (lf 11745222791) (lf 11745222791)) (node (lf 3825655861) (lf 138550679928886) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771093) (lf 1130517868967493702) (lf 134704738771093) (lf 134704738771093)) (lf 9224480056519836713138)) (node (node (lf 10478164998020038606860) (lf 918841536836894748) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564735) (lf 918820091662532636) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 7305793433487435923464) (lf 6510321741) (lf 6510321741)) (lf 13872496543863466164280)) (node (node (lf 3825524745) (lf 1144014371850010678) (lf 3825524745) (lf 3825524745)) (node (lf 126457193447558) (lf 1117024657037197398) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925315) (lf 108861718052886) (lf 1925315) (lf 1925315)) (lf 3195149))) (node (node (node (lf 11208417415) (lf 3539287) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740197) (lf 131951999451166) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965261) (lf 11007123492) (lf 7583965261) (lf 7583965261)) (node (lf 1080992568731861164) (lf 135253218738246) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 136352864600136) (lf 136352328261814) (lf 136352328261814)) (node (lf 65426781003799) (lf 1044949473161969744) (lf 65426781003799) (lf 65426781003799)) (lf 134706483601589)) (node (node (lf 1302685) (lf 918821190502998046) (lf 1302685) (lf 1302685)) (node (lf 12819292319) (lf 9150666011339979096094) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 78074720927756) (lf 16980353229) (lf 16980353229)) (lf 1121531563521802424)) (node (node (lf 15772016811) (lf 1117002671837872200) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 1130522262853320712) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 9076626836764408348708) (lf 16443547845) (lf 16443547845)) (lf 3522845)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 61026049810471) (lf 1135023662652096579) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502109321) (lf 738675560569667598) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 8560226090190170095654) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 3309929) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 109962840309806) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 882806692436803640) (lf 5839167571) (lf 5839167571)) (lf 140203773485231)) (node (node (lf 954862087519248530) (lf 704579) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466523) (lf 17046683734) (lf 1466523) (lf 1466523)) (node (lf 136904298930377) (lf 1099005862830047336) (lf 136904298930377) (lf 136904298930377)) (lf 66528440148023)) (node (node (lf 88255274414894044026257412) (lf 1144021519279570988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 7527172400960118521908) (lf 1613893) (lf 1613893)) (node (lf 53332555800657) (lf 91268994875406) (lf 53332555800657) (lf 53332555800657)) (lf 14093884496544902398014))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 925743) (lf 1144050657881211000) (lf 925743) (lf 925743)) (node (lf 44535388872717) (lf 747682760227078164) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 114361557975096) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552966797) (lf 3375485) (lf 112711552966797) (lf 112711552966797)) (node (lf 100617327796375) (lf 131953475846196) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762089264516544363790356) (lf 1130517868833275972) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507192074449)) (node (node (lf 100066162565254) (lf 17046986878) (lf 100066162565254) (lf 100066162565254)) (node (lf 8389107741) (lf 9297933718055750565916) (lf 8389107741) (lf 8389107741)) (node (lf 1827027) (lf 6125057697579801018376) (lf 1827027) (lf 1827027)) (lf 1144050661371723958)) (node (node (lf 819750800901554310) (lf 954862082686738484) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412634141899923931268) (lf 9298167925027583557696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843843) (lf 101165002326036) (lf 843843) (lf 843843)) (lf 3326211))) (node (node (node (lf 4764803079) (lf 3211601) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 138548935098396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747527) (lf 1071941933532561430) (lf 7449747527) (lf 7449747527)) (node (lf 16980517093) (lf 118760409858116) (lf 16980517093) (lf 16980517093))) (node (node (lf 783713206178758790) (lf 10469531676) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8120639543) (lf 116561118134336) (lf 8120639543) (lf 8120639543)) (node (lf 8117540287063797563540) (lf 1071965573368102982) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867093)) (node (node (lf 1302559) (lf 1080953531236483100) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 1080949679992782876) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 107761266884616) (lf 8389369941) (lf 8389369941)) (lf 136905775554793)) (node (node (lf 3825508361) (lf 918841539252813888) (lf 3825508361) (lf 3825508361)) (node (lf 57729259987013) (lf 9372063005305799114848) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 127553416003606) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244303))) (node (node (node (lf 1188989884648439812) (lf 3391835) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103916265447589) (lf 95669054717996) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418185) (lf 882796796832153638) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 127557308317776) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1007677) (lf 13690912844) (lf 1007677) (lf 1007677)) (node (lf 103367511432038939215151126) (lf 1107999867945271376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905641205941)) (node (node (lf 1843359) (lf 1116999920575774750) (lf 1843359) (lf 1843359)) (node (lf 17114325151) (lf 8265006130714777223212) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 108861046964236) (lf 1826911) (lf 1826911)) (lf 1024123)) (node (node (lf 3020251149) (lf 1144024269602144328) (lf 3020251149) (lf 3020251149)) (node (lf 57729796874249) (lf 1130538755527983112) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 8560181053094384680996) (lf 7449944167) (lf 7449944167)) (lf 3473695)))) (node (node (node (node (lf 1597579) (lf 3522875) (lf 1597579) (lf 1597579)) (node (lf 105015105872015) (lf 136347495612483) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443769540) (lf 1130504671069667342) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8121098345) (lf 127554489745446) (lf 8121098345) (lf 8121098345))) (node (node (lf 11610988683) (lf 3482023) (lf 11610988683) (lf 11610988683)) (node (lf 93694038668630720082395158) (lf 123156980039726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309199059) (lf 1130517868027969592) (lf 16309199059) (lf 16309199059)) (lf 1080995317913796782)) (node (node (lf 30238650327059) (lf 15033983072) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056347) (lf 139653010145376) (lf 2056347) (lf 2056347)) (node (lf 136354476007624) (lf 16846225512) (lf 136354476007624) (lf 136354476007624)) (lf 113038991888536552793096246)) (node (node (lf 810742502000967812) (lf 918829992434565166) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926090784102505085681668) (lf 8855337975369133785142) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348688) (lf 107761669537806) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 140204310388927))) (node (node (node (lf 11074084997) (lf 3227975) (lf 11074084997) (lf 11074084997)) (node (lf 7583834157) (lf 94568469331996) (lf 7583834157) (lf 7583834157)) (node (lf 14027432139) (lf 1044920335634071572) (lf 14027432139) (lf 14027432139)) (node (lf 13355992209000575352874) (lf 127555697705016) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 2080497675) (lf 3473789) (lf 2080497675) (lf 2080497675)) (node (lf 7010591510958326464662) (lf 105565330604086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530389) (lf 1071964473856475204) (lf 119311307530389) (lf 119311307530389)) (lf 7986896979)) (node (node (lf 1286299) (lf 878288799225069596) (lf 1286299) (lf 1286299)) (node (lf 16980123837) (lf 7084369465202851627036) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 90169080578056) (lf 1728715) (lf 1728715)) (lf 66528440393817)) (node (node (lf 8486322024707295297670) (lf 1116999922052169780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839069255) (lf 1080980466318360660) (lf 5839069255) (lf 5839069255)) (node (lf 1925349) (lf 8781587009179482718228) (lf 1925349) (lf 1925349)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 3375445) (lf 4765048839) (lf 4765048839)) (node (lf 64324987412501) (lf 98966650126366) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449665551) (lf 747687708499165220) (lf 7449665551) (lf 7449665551)) (node (lf 16980517037) (lf 7969930297422576746566) (lf 16980517037) (lf 16980517037))) (node (node (lf 1712271) (lf 10603749406) (lf 1712271) (lf 1712271)) (node (lf 8120705081) (lf 136352327729216) (lf 8120705081) (lf 8120705081)) (node (lf 9003002018649834291348) (lf 1107994370387132486) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 68727329169461)) (node (node (lf 10551960982613777399822) (lf 1135014318951071772) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 8855446047466539712540) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 108860778528776) (lf 8389369885) (lf 8389369885)) (lf 136905775456441)) (node (node (lf 860169) (lf 1080971125838446656) (lf 860169) (lf 860169)) (node (lf 44535120453641) (lf 1130485978969063432) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 6789149506826970382372) (lf 6778560549) (lf 6778560549)) (lf 3211543))) (node (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025317) (lf 109962706092076) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 936839992360697894) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523751535) (lf 127557845188696) (lf 8523751535) (lf 8523751535))) (node (node (lf 29139004465157) (lf 12886237248) (lf 29139004465157) (lf 29139004465157)) (node (lf 417835) (lf 138552156323916) (lf 417835) (lf 417835)) (node (lf 66526426882133) (lf 1044953871208480856) (lf 66526426882133) (lf 66526426882133)) (lf 139104664330421)) (node (node (lf 1843393) (lf 1144021518340046878) (lf 1843393) (lf 1843393)) (node (lf 12953575609) (lf 8855337969871575646252) (lf 12953575609) (lf 12953575609)) (node (lf 6510338079) (lf 7674512145478718750734) (lf 6510338079) (lf 6510338079)) (lf 2089211)) (node (node (lf 11611234469) (lf 1008918479804039244) (lf 11611234469) (lf 11611234469)) (node (lf 119310502125765) (lf 1130481581190922252) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798663) (lf 9002983975657512042532) (lf 7986798663) (lf 7986798663)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p35525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f0e0c682b30c2606e27b0c18d1ec13f064418861917621827dec3891f793efe30982b30eb5134e7a7854901ea1292261c4d309850e8e1c383a29f7b139c1e2486b89e614ac43588af10f13e7e0368ef49ec3184c7cf47d39ec21f4a7ddc0731de1200e40185bb1042224a25fc4bf0a913ee62b484d89e5715f47954f918a0e2c227c1c8b30fa53b9e01e807c90871794421416382c604c2002c005024d210e2668f909033231c40c83008f5f03a401787ae907f178432086b30cdd20062e6869e879b0e44303840f0799137e0c68ee689b7136c29784de8faf20fc45487d7018d1ebe300805f030a0e2403f82111f061edc3da87af104221fc45a884310021f541e281ad024a031a1dcc38f07713ede2df869e9f6b181431a4fb3862a088a3eec8b30fb93eae1c780451f553ec615a82ee84f309e413883209f5f03a40944fad8b92172c0124fab889e0eda226c44d088615227d4c69b1f4f1c842eb4fa580ae3e3a15dc6c706410ae615c82bb064106f60c681bc914b22cc4524fa38f8a01da7d0c6410cdd3e7e15981bc9f3b190434f4f9b8d66180c34f4f998d663c0a7c8c38f1f213e5e359869e9f2b1f9c3f94f6383de0c82418cf6310613e360168f8c9f2301247c84f938c123c927c8c41507713e3e1c485ff09ca0f127c6c3870bba12ac1d14f578722100c7ab4f8b80e63c027c4c5ef09963d627c3c5ff09e20f12163c06300f90b16162830d058d3e162f187650c713e0e02c807f00111f8600581308eb71b0c3ad873487930e441e4429191361f82146c291060a0a327c0c13d0ef215f41b187971d260572773c0731dcd2dce1958325064e2dca09bc5330a5a0dc43d24133826e005c0994f7f8e4e13427bec2d90e193dee16782d9157d1c3655c82df15551c1e07681128ceb1c342e087068ce319d42df86709ef30c2c18187a6900b227c40244c389861522157c2af05560c827bbc36d057d3dd607681308e6f043c14547338e66171c39b4f7386ce3be240fc8d1060220b440f4815915e20527b8c7170e262b427b7c49f0d9d228645a88a09edb063c0f480249ed700642eb4f698712017c1e248a39136228a7b3c24b06413d960c6860f0bad3d8e45a87c4901322a4404485b90fe216a41dc83b1ec322cc3e14f5f87ee0f745f54f5d83ce088a7adc4b5117a218e45788629eb30e3c20b8f5780820ee245cc5d70f021b242a447fd8c0618d20cbc1830ffa065a3dcc8b90f72220c2ce47878abe1e1a456c32906f91eee3dd88ac9ae30cac3c443a1870e0e82018c031007235c27aac8b310753d4e29a854708a11e263bb87889e9f1e047a74f51870e176c1f483a09e9f1b142a44f4d8dfe1e3a7a5c0ed02293d262c883770f4d3d1e2b483a708a13d163d182b304553d0e09e835f018a057a37dc6fb0dd6175a7a0c7790e261e4a79fc3350f193cf6444888b10513cee3bf836b0f4d3ce627b8f379db61fd279ac13b0b3a12bc0a64f3388ea3cc633f8e7882371df43c786c30bd2175a08bc117001e046a797c18b007e17c413f81a48f6300243d887ae879f01c41e74f2d8efe1c843d285370d9d3cae2cf87991e53231444043cf872218441e74f278bce18da792c18d056206f2268c3710f45133e267851a8983130426885489e47094c1904f218df21dc278fc24b05813c7602481189e3703b409a47a98efe1ea21e5c39107953c661c7818b0096009278bc5eb08960ed278ac4011e211f6645a87d8985f30c46178548906f17cc02583b6880b21fc41b43cb880a0f2a789c4071e23181c7854f0f895a2b9a76ec0ef0641022e0a2808a90e7226c43947f19dba1fc2786c39107953c2e1c883cc9e030e447804efd9dfa1fc2784c67704513c1e2318f058f7a1fda74ec5ed0cdd1e1e3bb878690ab3a7442a4f038c821a6a780c61507993bfe30981bc9dfb231c4404efb821a041c0124ef983ce08a277bc56909ad3bd61c883ce9de73b842cf4ef1872218541e741bf831a18540df4eef8ac611fc22847d191521f42429c8c710a51f6e44d87da9ddb1b0c3814eeb8ac61142774c8b510613b9e30a81bc9dcb2204433c8c710cd3b8e3f388828f7b1ef442a4ee19d36220a76fc8671dbb231c45b486d911621b276dc7bb10d53b6619f83828ffb20dc43f87fc9daf204445787e88f471dfc3d14ed5906222d444a4ed38db20cc43c54ed19d8e3b3e320866c9d9b204445788bc9d97079c112463d8c0a18ca31dc63b0b7a18f2764c5c70b9a1a6a763c5bd0b7e1a6a762c7bf118122763de889c9d4b0ccc7524ec3918a22da760ce9b1d6d3afe3bc85870cfe1e4a75bc32f1d6d3af61648ebb862a08b275cc18f03220c8275bc7770abe1b643c54eb5911e0df2759c8250fcf22ec3f3480f9176203a758c393072a1522757c4ff092e12e2756c2cb05453aae24b84f69d5309bc7504ea781f21b4426c4ea58abe1e32751c24b1d43079c1a083209d3f04ec2af814c911f3a6c412482b85b62ab23ffc24705451a8e45987fe8d431a842e286a28f831f0441547ad8f5a223c2dd4e9d913e233274dc8bb11713a563bc8e949d33208c74bc8c70fe13a562c4813d0cfe0d8c3cc815f1d27233c3fcc88b0ff1231646388c49d230c1416047ed918a231c41147bf8f7e1fb2747c4751d1b15ec2cf4e8b8276154c194814c8b4704f42bf835502b916862d185230b41) (ReplayFast.packedGroup 6 0x429e2c48363211542963408798813f027c01250a384960a2a850c5eb0771427e40d88c0a13b162c82b509b8aca1e3a410c821087142662158438a12f06a4150506b866241ac3c55095902a1fd2849c60f0371424634a8375044a01ac114508f918a1e62846c1af019e088a432c7ef10c9422e33f8798a1131c4c3cb41618b1203140b05087840e42162f681a4a1070cdc2af878ca1031b44145507f8856119283ec8c110a2166283dcf0508c93fbe3058feea0f3140c2d0507786c61e5c83ace9302bd41ce305872ea0e318441e4485590aa1182837c68b0f3141b62c48125077e3c1c0b04bcf8e2a1c6c5e7506b9d9a09b2834c8c91d3620b2833c55720cb1b5c3c550638dae1e1a830cec30f15417e40d88cea0bb218c25a505b86ce08a225ec4bd0a91416638d8796a0af0d7482ac7150f2d414e7618796a0a30344114504f9d8e180c31b504d909e1faa436c86d119d208641088c0a09701244575049823a1c3c161504780e23c32822c5e7208700fc0d146498c920c820b1c06902c541060788112a07f0ddc2c887a4a07b16343d24fdf89663f7a804c06b201120062e38800a077010c0d1502b8be640aa814c047205140e602180e6a06f17cc02590109e4b01bc7925035808e17c414281a4a06711b458c50318be6012c1dd502f83e20c82324c64903e140b62e685bf0e1140ae02583b8889317942098045089140a62f3902784fa0692812c0731e29408e2ef83a0a043092c161501f8c0e1da4205863890771da431a47cd907601da3d5c7ab0f9a026280ec24b06da0b0a80dc03f00f940662de81a2a02700fc03290129f07179c0d1400580b23e0c3ee8005018d405e25683a2a02b139c1ed83c4a02718242f39011837a06ec0d28ea30345403e2f981a4a01b17cc0d143cd80ce0f32805c03f033d4026110889889930dbc16144bf899212fa7dec05d1f79364637285d6840308046c84d8f91021672100cdfb08b2363a042c2010c8a0212803c365070540162ce880d1105400e1258286a003184c0dd4d8f9b1e37e27ffc2531edd3ff60f785d69ff70ac40994d8f9b1e01947784e038c92021604281f09b1f363c6c84de79642140c58848a98c1622a26f0c6f909a9363e6c784591bf5363e6fd8d8f1bc2019c6f34d8f9bf6363c6fc840f00ce07347014ff982ae3fde2ca81809feb180c2f086b30c693fce2f086349fe30dc41904fef9d921ce27f6c0631ee93fae3068ef49fd30a0426a4fe7903a1f927f2c56109ad3e1e18a8f769e030a642748ac69bcf116c77a860d1bcd380e22d8ef50c1a380a6c7cd911b1e01947808f869fc7042407b48b3806622ca6c7cd8f1b213f863b4863a9b1f37ec22c8d8e9fbf17741d14d8f9b1e3b4c6fc4d8f9b2237ec79a84591b1d3f7618182c89fb701042f283b69f0f3e1c6fd4fd980ca01f27e9c6050ebe18e27c3c4591bf137b612880f69137226c6f681cd1bbd3df62b48f4d89ae3d1629f84509e8321644194f3f80fe1ec279ac0671e193b4e0338f109d7b16440b64ea58862022a633cc6518ce1522748c36d1d7937ae3b184dc9b1f37dc0e68de09b17362c22c8dea912f140c574485b90b6225a463c17f0a3d22ee7488382916b07dc12d880a916710dc7a848af8bd60eda04ec09d004922a6764872e913f116422b8d8e913707740e48de49133183c0dd47db8fb60022449c5531e69134e75884d2912301bc7e9488b86e23d12224c38f089122261c48f8690ff0dec7be487d8eee3cfa43dc77d1e9921e62c18f40829b04ec0a64159827a05620afc13d02bd053e09d814e829704ec0a5439f870e0e7a1d2c3870749058609e816082bb04f40ae415b827a056a0d6c18503590f161c483c48f2b1de43ca479b8ef21e6a3cbc7790f2d1e4e3bc879290ef1ddc752482d8eee3b4a3c5c7770f151e363bb878c8f331de43cc4817905a205a3fdc82d0ff51fbe41687ee9037222c40d485191162222410c88b10a11ede41087b68f9720843e547b590fe1ed23f1c87f0fc5213e44f884e908b22bc4224811915e2042406c8bb1019202e45d880a909722ec425463f918e18fa40ec8c71039204e46388128f67226c3d94859915221623e7c8b50f9d092645982488f5722cc3d5463f913218fa2ddc8930b7521d644885ba8a5721f4295485d90f214aa40ec8750a55206e43d852a901b21dc295449d90ba1272180c81d0601202e40d83008493202c12447b3901a0922004c7b300111eae3d580088f6b1ed400447b78f6e00227ebc5cd0cd93e9630683c89ef30f8c7d24f6f8f023dba01ac58d1ef100c601a80309e8716247a143cb80e20f2a78bc38f1e2d3c9e3048f2681ef050c07b46cf8f021b3a0f8c18f03e11e863bf87a08f4b1dfc3d247a78efe1e9a0ddc18d037506e60c681b888670e4c2194155827e05520d3c18b034d06960c581a48343062c0d041a38316068a0dbc18d036d0eee1c783ba8f1f1df43c742578322095a252c3950949067e0c5819e82db05040b643b7871e0eda1dac38f07693bfe0378efe9f2701bc7c94f498efe3d220dfc073037d20de1c78836889311241db4fd5862a0c3c1604fd3831a04cc06881b69fa3100c7854fcb8a560c047e5887a9f9f019c7854fcd8c8219aa7d5c5eb1f553a8e1b68ea29f97222c40e4fc980ca3d827e3c041082e0b1a77fc18d057a3bfa7e2c7b11079)) (q (ReplayFast.packedGroup 6 0x50c184853d0a6a150c0a28f19040e20fc07e845703a631aa040c081181101565fc8d1d0a8e050c29e85350a86051402a83df07d632cc78c80fd83a6319a02ac4072286347404785e10286051402a8c090396074c0ed8c031802301c78c82490d66020622b8c1280af11648958bfc80ab074c20391431a3a023c2a3831b061214f429a854300aa081c63385e108ae31ac32086b3107e19b47a980fd17c1015602a84072286347404785e100ae05140a18f1919662f6401481390396076c63d8c990c1206ec0de8f9320520924104829318a230f43538080813732fc04d8c2080af101c02a91431a3a023c0ed80568137402463b405780ae026c29e831108ae116425886410c063fd43af87a50d661a6a258c547063614f418885350a8605140a082252241026e0a281431e3200a42f081390c1206ec0de8f930492082414986a70d660e7c22b809b18ae2f6c040439f88ae32fa124c6091e4e18d43b4842080af015c01481cb18e63e8c3e7912f183a402422b8ca880ab00a420391431a3a023c2f08547028614d40a281f303f201543e287c31dd23d540ed82491e32114441f814502863c6488e8047073e115c64c8cb3187a06847ef8cda873f32fc04d8ca91fbe068469042498a8e14f429a854318ce318c02b8be11f263d84624888918d903f61c7860302860c2429a8145031a3d9401283ab22ae18ca02ac4072286347404780fd00ae01540298c7b18a23e4c0a4c1db193103f60148076813731ac65490291885023e2a38143027e14d40a28c0f17e233bc669802907be0e2402b809b029207e4634818b1e3211442118cbb169627944f3808f004a011c61f8fa31dd21ec407e839e8293303c5f88cef19a6026c02b83df0052151c0a1813f0a6a05140e98c6903163c64228842319762d2c5be89e7004a011c0cc8c3f172e040403b8831073d026e0a18145086e32ec78c808383a631a2040c05301d201dc3e287c30f8e3ba43e787dd10120e841cf8099013604a409382430b6216d425884a90202020c04081490b0a0d541248fca9a3b450c78a8d1ca03f1b943674f158bc2101c78a915d203e43ec788515d880e3c44205830906220e0c29a853d22b716bc09f8141030145662f083170a8619047fa85d70eca1d7c36751578dca1e3a8aacc7f18ee317c21b81f916f9454e8a18bf10396321a203d143080e34727d0c1db1949101e5fc80df1f42101c304860722a1101e06f831b1f420c4411486b90bc2101c0dd91518396322e6458c7b08be30628a7cf3d1d1d101e2038636a29b178418485350c6e18ec2e287630f1e19aa8a3c383030144a6171828a9f43190435a91471f4244a28a5d0cb0d353e862f08fa10cda180c184853d062214d434d84830c661e3c3ab87a4a253451c8a1912917e108ae023822aa25319040e581d303b6321c6348ca5031a183c2f6911d2252004c2eb5147a28634748a5853d0c061ad43208311228d452e30186b506120c6c10385ed0c6a180c32086b506120c6c10385ed0a6a1d5c3c7866b090618da8a4ccc307b233928a2c5eb2289451e3d2869aa28b111c7d0514383be2fe28a0c057078944fe3208f649fd3050c09f85350a8604547f48112a27317ac89c47cd8f9a222289ec199040d44ee2f584112273111c1db512da25a1e3a89bc6f10f1d3eb60a181451f5944d62e28672a2671acc31b5131882a1da431c512f80fe0262896c5e30ec618ca895c1450282035c11081cb180544a618b85431ec20684367512781ba08a2892c57f21ed448e09f814109220602890c0d7185d447e88f82150422322a88fc5470a7a14d42a18c19042630ba88ec143028a068c0c585c3004926361aa837c9317050c0a2898b131a00925f2d11b08322f865f081c103a62f925f0cc5f03962f8288dd11b03aa073462f511b98d20704643487b8ad60d1443d41a184fe068288cc097029d445e32686590bad4136236854f012e053c8269106a22b17ac2f484d4a2271544888ceb50f19443e2b990e70dca4412886c351053e0df4413c815104d442e2be87790276154c406422b850a08aa884c1ed0451441e2a7843ca20b195c32585d6a2071bb437e85d6a20315f482a90ff9e52167287ec5c70b7a1c2287dc4290842181c77a505586ba415287ccee30b3902d605a8154a1ef057c87acefd0b3943ce7288d6307b23982878c50d0a0a2c3a7d0c6b51f4143be1f583e91ad543b67298d5707ee3962875c56d0de2439a84fc777213d43a63218432a1cf0d2c3c7422b8be2069a113c22b061e089a43ec54f20fa21f2872c69521c1427e84f878ca1c71634870c3750f4d437e30981b8a1bb154441650db8d0243661b1858b0f31435e30f8754a1ab17b40d1508181f24202869c55b0f19207e3bc8715048e207c3cb50d18d9212920fac1f504d1433e05d8f08a19b17b40d050cb8e4e1e92766cecd04d543262a685090b3141562be9054a18f156c3c550c5918a422a861c55b10f9430617f81f504d542fe34a8f7e887b10ac21e50bd89fe1b5c3a844f7892e13fc27b50bb8de61e3a7bbc5e91f410e760d78f7687370e741cd87b510e942e6395872d216f196c85ac64f0bad42ce1ab90898b064222858c3570f2d422e2c3908aa15f230c83150ad86621b7c3c550ab8b3222c642888b0a0a716141b1871320a6418a04fc0a9013d42a60f383750451) (q (ReplayFast.packedGroup 6 0x231c20387b104861ebc072841d1dce0184033809b131626023d7c03d04861ebc03e806100ce03944ce8981993a307422c8c988f5f01e402b4407918e17841218309062e101c4c080e5083a01f4030806500ce026c07087af1f120a2c0d280e5040207440e08c728f5f262c61d8c9d183a31cc64c8c07192e0f4c3d78c4c9317072464549818486262c4cf8419081e1ec44f281c91301267e121898b133b0c4418b80e501c201540328067057e267c4d0899d13cb072462549a18392320a4cfc1c918f526762738ac715d20a541ed8c7e93171ec46268ca106360c4463980e101ba088c02a8c1d0422019c64c84e71539231e4638243194a1ec40e48c86918f090c3d881dd039a31ca3d8c06500ad090e121805700c2019403380631896305462881cd18aa03f422f8c568b631d7c7da42438486101e005803b00a9090e12180e5023a0c4418b840700ae01840328067223617842d8841d0ed23f4c16488c705dd16c67f489810382080202bc0e501c2015a203c24301ca101c03e84b1031a2f92203c06100ca019c88d80fd0402070463f87b11831090e072831b0a7a0c442f68f2f034a068c13e820500aa018403282230486101c2d886411316198435088070f49262e29a8543106e40c420b84d88b63015403080650b62260c03387b0930731fc0e68cee900f182c34f44078a6a150c20c8fdb214219847f084d88487081402a827d1e5e17b40c5840700f2090a203c05500ce019403084068487151c29a84510a86137402a806700ca0184027801b03e60c5c07e8fd30d9e260c353839f0c9e0dec0bf85d70a3217d44c0911f0486201c3518f55035a0a7467b8cdf202a341a4c1c53d0a6a453431d82e722b526062a1853509ae320c63d8c77186e139c2568b02928700f408a489f8b16057a418c6231daa22ca1cfc39f00aa01ac03087db17f1202629e87dd86221e9a3edc1cb19251f1e74c837c873f448c1cf47c58b6a1ec622d845919ad16d62a3853d0a6a150c6138c2f08ae308a1cfc055073e0194073439f81ce14f429a915b00aa018c1cf8311062e01e435d85e10ed23f4c16482ee873f1ad43598055073e039c0328067080f16c42038c7b039a334a2d8cc2b039a3062203c40708b233ba203c1cd08b231fa1cfc0550d6601ac03091528493072c0ef8c86828b072c0ed8c7281fb006400d860322b1026e2f08603226502063ed810280ab015c072805480af33e402a8057031a12c4124839f01020f741f48cb281030e7c02b80810cee01540c684b1035203f46598459013503f60a2814300ae063420380250b86092435780810c1e06ec10481bd201203f402a8309027e0c440a08437116620cc0ea880910b211f42ca818106f60e0c12182e103e6069c1004407873e092402b80550102402401f81d5182e1164632439f80ae01540c680810c1e050c0a28391073e0092124c0570a8e14d402a818d09621144040860f037a092480480fd0636050c1848145197610dc2038391004a00fc1038c6903f22a02203cc2b08b2334a124c60f0c8214f4188824881fb015c040860f0c8214f418881bd01fa303c124c6b322963fd207ec057010240245fe8055031a050c0a280fd007e00941c88459181103f60ea8c00810316c402a8057031a050c0a2808119de03f41c88025007e07546fd40fd810233cc02a8ccb08be0374613408180aa015c18d8311010200fc7d684068103015402b85b101fa151c29a818d0962114418d8309040e09240408615073f01ec78540818a8e14d42288081073e10dc03d8b7d07a60fa4669439f873e32ca124c143028a00942e185cf0d7619ba07ec1f30b6a03f412445b5807e447207ec5b51de203f22dac3bd010207e422b8c6a8b63015402b831b06221824203d12703750926606808f83f237ea02bc08f00ad03f62a3853d0a6a150c60481f918cd015e18d80570622088c07e911f223604e63208f9a81fb04e4188831b044603f41848057040e015409f82490b9626044a181f9012e31944cf8fd11ea5092607e805700aa12c420383d12236151c29e85350a863c4412444b1828605141c780410049101e09c831b01fa0c2402b820700aa151c29e85350a86114488d8407081e09261248c7a880f446c2a3853d0a6a150c788915504930704633413980ae300c0e08c0081fb33e404780fd06220c6c04782230a8e09241848057040e33e402a8535080e12c42288139086e16d42d881f900f62df22dac5b5131512c6188831b0446101c0a1814500823eb401285d10962447c7cb911a8b6b07e42d8c459182d12c65f2899c880f050c0a283d3027201047d680250ba2101c7cb911f130207e444f440786120c5c1e883dd07b642846348cff099613340fc8d17187e0a3c13389828493023c184831b00ae081c2a38535071e114467c8311044603f4124911f107e446a02bccf900aa151c18d8143062214d40a2818b1e3200fc2288fad004a015c047822301fa092488f8f9d0d66101c22c8c18880f08440e68c2a8493268421b813988b2308207ec45917f9023e06e805480af0e4402a8c09196610dc06e839118f60c6c1888223184608444d04055880e33e45fc80552286101c68e808f01fa04e421b8c0900ae020209cccb308ae116465f8c210c821acc301869f0442072c63b40fd80aa2fe420384352286347404785470636) (ReplayFast.packedGroup 6 0x7fc1905129916e231460151278c0a1ea283bd0771a9131fe2b68c7e8ffb18d43fe86050f45448e07c8286a15f0cdc74f87ef215d44862528548a23f16141b18c03024a3ff288ec361211109d613a8320a23738346a481d71bd144663df898aa227092c39382c0a20f018c09a403b8076081a860c1e704463b2c05d86772182227a873d09321be1e8a867c2290446183c863c0650379430674990d8a16b1c9c81f50ad895638a2852c58318ad42061b98ea0994b15b465250779a7e071c6b5504d84963f2c751878120993aae74f878701f23aaa837c2d3159141b6195878aa0b30b7c58d47958de630ba10bc2170f2941361258ea306da1e0c63b504989be089a814c60b0e711f6e7a4868d0fb5408e30e8754a02f3ac408d50158b0e41ba806cc9711a13ff6749815c9fd33024824815c9fc306c47654fb786ae3eda7efd0d9219e227a7edc78d1d8a262a7e8c78303d60c827e5c34103361bdc1444fb7916e230c769cbf9192d0bfe05b8ed2842f0bfc10b82a09f6b3a6c3c64fa98286093475040d58abe0cdc7d4814c81a70354069410b821602d27d6c81711853ea676287869f4f1b443c54fa380de06ea7d0c70305153e6e082810b0049090e1b8824b0c623c3c7bf87271daa1a34348903f05820b0c1218f65004604c27cbcb1b05aa2b2239bc3430e6d3e3624b899e9f1316f47db4f6b811a262a7a9c3a919950c6e18a83070636347279ccb0f024a29b2795c315060e0a22069c0d300493c6612786ce9e2b0a241458f11808e068a787c24f0dd23cb2779c55b0abe2d42778c24d00493b5637b876c9da715c40aa4ebd81360a3a755c6d1051d32763968c9c9d53332c00580411dea109a689c2251a2608a2690c42f086207c268eceb91ffa0c8268bc0431f05344e03581bc9a0f18c435d4cff849e0c8267bc38f0722107a0acc12502b133be2e085bd0e69337e1908eb903d6175a66dc0450775335e00e813499a71b242eb4ccb8852107c0338ef4836f01940db4cbf83ce0d0402b8ea9040d022604481f0997740fc4038f48996709bc1904ca98b220ddc3d44ca5821e0552650c6990bad327639585d698f7145463d4c9986a23ad264bc7c106f9324e2c2815e99170d540af4c8786de0c82641c1250b0a057263fc341021e02dc0aa4c7b874e136a63bc5d718e606c41604c738e461ca42eb44c984961322637c68f0d26175a636c35b20d931ae3bc8f2a982f15b460b4c6987de3c3a633c32b22253196199904c98c70cb48604c138df2304a62bc36121492f962b68be4934315e44d047c588d21f1262ac46d220d31462f29130912f162c83b4037806e405a3bdc50d112d18fe3bd863e893b0e3424e47b383121eca610c333184130262c58c0898070d74601498b866e262a626c039204506862f881a09897155c8564c4387de3e3261fc0371fbd30f619a90c6911301744444c3b80964032617c57321cd30ae20c8fda984f429c7948e8e9847153c23c859e9843157488c4c1d8aba0df47599118983320dc7d58206982f026c2f681a5182b04340aa4c138496043c8944c0f8b1622dc74b88c502be303610a90d898130d8c3cb4c07866e157c3f38e9b029a42043c34c038b064162600c7230e52445a5fec58d06e21e92242c563090a16ba5fcc58b1d2e23140ae82990f2d2fc62be859c97cb043c37c84d897c30d0409f80ad1d4614cc0aa4bdb8af2154c2ce4bd98d2a3d225cbcf3902b9020603f802f01012df62bf87790b3e3cac44086771d2e3dcc05d815e969716744f2cf290f2d268627d8eaa933f10ac2aa852a933b0cac833498b8abe053a4c0c3750d2a1e8a463c4eb101920ee3928fa68fb70ddc2c88f490f4a1a447d347b186ee3af2225c44108961522153c5e9227d0a9615382f905491ebe20c8ed28d6b122431b45b18c0a1d7431c454380c63c6a203c0650c2640da1cfc6410c1a1a6a18bc6091075092622f8cca8487006c7b541b9882644e20a4c0db00a90516227842281fb3bcc3c640839dc21e32039c447106d015e07e80570492020c04d805500e600ae07e8057010617b404d80550016068c0f98145034a09fc13e824900d6013c0ef8c3f181e30ac015807f19a617b4184853508be11646898cef0c821ad43c7866b086a111c04c91490f9e3e8a041c1df0105015e02b8bf8828b077c7d040fd8bc2090c0c5809b00aa006c0dc860501fa19043598fa91fe903f602b8bf901fa05140ed8ca8828b015c121809b17f203f402a814500e60524035845f03b6307207ec1b90bc2090c04d80550016069429e831101fa16c43af839f0f4e0b8439941b98372015c121809b17f20154037807100d2051407e91508373015c5fc81b90c121f6a0dcc243013601540058f830bc2069400d805717f2062c18b8543080e1ebc07e827f0d9e175c327863505c61f6c18d831100d608a40dc47af8bc2090c04d80550016069400d805717f2062c18d8311062e150c16187af028a01ac0dc82290c82175c37486ce8f5f0c4429e85e1061204fc29a81410c6a1ae42d79146880f090c04d805500163e0c2f081a50036015c5fc8311062e101c16187db0036178418d8311062e150c03581b9045219047fa8f650ec61b3a203c18b0bc20c5c2a1827f0ed21b3c85a86348137010c04d424380ae2fe40e98c6e813717b410281a280af026c03180568137)))) (q (q (ReplayFast.packedGroup 6 0xc1c8df526f84fe13725a9c5510aa6153c5a9526d8dde3dba935cc3b09ae0a1426a5269a22a19ca263c6ef1e2912f626384bca4cf0d041454cdf8682337a5aac5510aa615345aa52658fce3082931ce5f1ce20f946b0526186e21ea292fc5eb0769336e2f58cdaa4bb00f41474b3786520c9c1958b36a4b73bf40ae52598afe43d40ae5255a4aa140c2848b02996709dc6594ff18efe092c7f852578af2167292acb1309f62c22929c315060e0a3a778ceb91de20c82928c5c70b7a1c0a927c99d06563ad2926ce9b2185492e2bf83552493167c77e815ea48f1f1c0af524595ae142456f52439516140c54250f78afe0d5487b52418ef62c4c2808aee9f430a2c36191851f4148fe42885a0a47b15e42794cd7802a335a91dc5d30b921cd27efc8c51d2e079c1b68fdea473476c7ca8c8297af1b9c5eb47098ba6170c38447ad86ee1eb20fac13b020207d48ed4f779eee30ba905c56b0df61e3a79ccec30f190aa619082a904453b3e79c8ac88d8f482c3634bc58bc23b3a5cec5f10e092e665cc8bc517392e6636c8b988c9300741288648a46f15b426b518f86ee04fc3bf834b231d48d685a813499a73ac466985488f5b05043bf8eb90f5948ce12382a386b60a8a60ac56b09a90bfe1a382fe816715b41a380b3182948c619d9136a45f055481a8206a45b071c6b1522b8cee467e1ae919ea3bf0db48ef4b998dae2e62914c33f226d489e123826ca44b0cfc74f5223808e081a910c32b0f190a7e105829e9173184445c521fa43a1fca5d4c35b06c62ea290ec1e3065a202a90dc6d90f114866198878aa26f0d9489b48278b26152240fc0bb103d1b1e3638ca08543091c1a891d7104e0a828abc34922ad3a6674c91d6a42f0d2419052158bda19aa136c32f04da476a80bc3770efe050475c8653202d484e2b48549088613725e2c6dd178947761b391dca423091c13551a786ae469a907c4a30d9d4436123910ca41b47fc3cc510d859a4432905c5d30046095a904ce97118a3f7a903c32523f5467e2c1919ea40b1f9c8ed52038662434a900d1db1d8a312a8ffc337119223448fed1cf192d44de17283829d3f15ac89b426d820209b212fc8b70fca0cbc74f825f0f0d085e10b88b6a3f70d5c8fcc2db06f947de14e8c08a3eb208c46290888db71c5436d51f386a20d5c5d450978e2e0a926c8c6631075207e08e870f0cee3a4236dc35d05a2091c09e858b1812225c40f88cb0176078440a909704451b562b7878f0ca2198c6c845bb8daa1b6c2dd51f18c0e175a8f7c305058522ee1b287271175473e19b91ce83eb1f943f48819102207d28f6c5150ee947ae07d80ff0f6d47a6368876ca3c317b48f042b7856e088a8f3c2510641479612991e38dce3dba8f0c03f0349477e74b88c51fd20c547ef51dd83ce475446487f31fbd46ce8d9853f1e8d3b0676087f28deb1bd43738ca0a3b70cbc2ac81010299476641291d786a20df28eac3370abe3ed27efc3631fbd320e1ad8c82a3a722dc41650698abe41a484e51d18fce0532807c04b201d473e3f38e9b1d3e42561328786854704942c282a3212a057276bc1951be109b676b826c97af1bd42eb4bcd8abe0cdc898898a97970e541c784d497432f2c5d08ba897972f2c5eb871717992f2e38a871b1795204e4098822a39b0d5c8454ca18d2e32828e5c6410c1e1a6a8e4c00b0229471e7a591a2a38b0d14009910323870a2c02382889c8b1ccc7224bf986ba2fe43f251c18b160d8c0ae489f86c6227a8dfd1a3007e0a1a285cb1b160a142c5754f979f2e2b6a837d06f15b546f629b816c9e13078478451bb88b23672051c1ed01463a928dcc677044d46de33b80bb044d46d62e685c50e6946ce1d38ef6a36304b41ce51af8bd219b28d6c19d051946ae3d191a98c261cd28d3d00d0f3101a60d7839d00d2089a8c5c343194a043c8c551a5a12a0a7a83ad0d906c6162c83a51a3850e46140d151a18bda19b28cfc71b0f35467612586f70dd231da7b1c7831ec545b61b3916ca33717143365199825a04ac0125197a32a01bc111429b86ba162c604829b02b933fe3c08cfea32b08a411191938c1e06f28c8c3452175463e75c8573027e405c3208f488f5b15bc32890168da71b4c3d6410b8ae20d0c085518d90da13ca8c5d18520760a1a8c4c8b70f19461e74d90669fd3162c1b18e97118a3fa2865c3712195461614385f10515460e0b384d2a30301c409a4c878496321a8bfcfb50fe545f63fc8300a2f70a242f68f14a2f30cd48335177919e1e6a8bacd210641204e4628c08842f0d644628813042e20628b9c6310ee945c64478786a2df0ce48a8516d86720e0a8b5c7bf119d44c63f79130a2d31a443d151678a8214cc26b51658b223ac2893c603224d458e759837ca2c31c5c8afc497172f16145cb515d80c20194111515b83fe0a2280bc77d207e3d242c8860b202d416682c8adaa2570d04137912aa2b30eec8188045040d45561b38382a2a717242e7869a80770d040cc803aa2a30dac1c1514d8026008c08a514b8c1218d28a4c1db03be072c70451478e26225a6c9c3371d3d36066c982991b013ff61b1858b1ffa43625d3cd6b03aa34fa5d0cba70e262e828a1c3d71ab143061b190c0a27335240e68d6aa267092c15f4eab866e3aaa88cc08d22313f6e19b855f1fb544c6461878aa257) (ReplayFast.packedGroup 6 0x4b5e96b831306323e2c16441cf87a2329c7c581cf19114b6e668913b19694b662f6929b8f061e041c8929aa587154496152d78f021dfc3b086110e5d337666e873d19c144ee025913a973b1e043be827f0ece2e72960c7131a6147c65778ac105aa2b4a8ddc7810efe1cba8bbc7830f020e448f8511b9a020f945f749d199d2273666383d917f5272e4e889cb0e262732656ccad17de33441ec8cb8995b32b45f483e3196932b61ea83ef17d51d2e3a1874b195942ee85d83dd07d232d285dcccf07ae32da812c0e519f9404e06e8c249f9f103479a4fbd8f061e040c5838f0be6175a7a2ccd5197a0f645f94f13867e1e3a785c2e722a9390623c80fc9c3315a47a284dc9887162c1b08f430d161fe48bb42b7862a0ada439c3570aa24b0241cc68118d51f2e19a80fc8f9315fc2a892488f5f178430286368eaf0d142b290ba8d6b1f9c74d885111261e1a2fec2d523ad11261b587a4832f177c0cb441b86823a847e8869e880f018c77341b9880e11246af406b8eba01ac0dc80410016178430283d10c6e1ae41e88f0b077b0ef420d8e6907be39d220dc3e307ea398a1decd691aca0f6c6af41c3a236073c0e18d3e837301ac005860507a21d740dc8f0b076f0ef47318e4d07ce39a20dcc5e10c0a0f4496c406b8bc218141e8875d00d60edc0dc841b20e2112672683ef1cd1106e8388d5e876f1d7430285e100d606e41db8d691cd24094209c1cb1c390ede1e885e1076e1d74302806b0372104c1fa84471cc640940e58e188827357c8128d49039201220dcc3d10c6e101c1db841307b60f8c0dc8d64882735a41ef84891ce9101e2038d6907b2395a203c3d507c6355a035c75d00d6101c07283bd877a395c1e98e74877b0ef41ed92d6880f01ac2f0860507a218dc3ae84071c9a39a41f386b925ad101e30283d11f9d01ae2f0860507a218dc1db806b0cc2012482281d10f5e37e2035c75d009201ac6868d110392074470e90131c0101ae1e883db00d633e467e804903a237ec20381c91c3101ae2f083b70c0a1ad2024c5e10ebe18143ae8e3b083601241e8863700d60edc2098d4d0f5e38bc1ed84891c6d104e1f18e2f204a1f2a035ce3b001601046a683f507c638dc7898e2e80931d7c20d80491a9a1ebc71785e1083230ac02086050c6e01f40308d9d0912116471b40498ebe20e46e4805300d635d401480770eba1d7c71d88391b92310c71784e708361d5c72185e10e761f0c3e48f5510e63da47de850f1c1a17f40248e4108264b7471b406b8ebe310c717841b089238dc8dd875f083632bc6588605039638340359037259b074c6f84c438836100430283c88093129c25783b9009236da41cc75f1dfe1f2e0e58e0c88371d7c714875d1c761d5c721841b1a9a310c41c87cb005a4b340e58e0d00ee014c77f8dc888371d7c20d92db1c6d4b7680491ba9ed318047b452db879a38bc22c80dd1b39106e2f0860508364b6635c8636a59b1d7c714875d1c7618141e892cca5af394c1ea8e62a5ab019c7894ed785b23b5a969d1d5119142b68568e3aa5a313ec5ed52cf84762a22856d0ad1c85403680690b0a59b0f541f78d4d1f9e38ba718c56109a9075e6fd8d6103ae38c2965c53f0a621352964c56109aa4b1e29b85ae93cb15f44f243a58ad213520cbc19707494b160e88e3aa393005c8e44f959b263e540ae52c38afa0cac1ab859f1102220c44688c51d361f04858878b06fa1c3c36882cb0ee14b061958bf11696220c4468e9b0f8241b43a0837ca57f22744434d91a07e19446c852bd86ea1e8a95dc60707914ae628a8629083d4ade1b19088a3f30c948fc52b5818a41ea959c5790a061672907c32f0299444e171911284870b8c1214b7986522de20acc35b02b13bce2a88ef2a02b0d8480a4c138686304a12ac255241d2df61b18b7ca13f0cac84f40fd8aa203f28b1c32922c5385e0ea81c11c2d4ac61b08966981f0d4c607508f8afa423c2ce52af95e6140458b52ad9aa60fa46b34f918a1a3e42955c3350f154aa6199814ea54b3edc8614b7986662de24f4d2a513da13ec4f452a786563ed200ac015001602e2952c5010a0e282a8b1d163029d4a8e4a9895f0dae256a5b5c57d0afe15e45b545ef8bde0eea762cec5218522b61aa88aca543085444f529f9106167a94ed25b0b3d4a6e30a85d6a5070d8c6354cdb889e336a0ecc1d9038a385a940d2811aa64a0c6b35279a4f213724f2c9e50b3d423e8478880a533167477284f4a52f15f485852958df21372949c0f102294a460e081d31a854a3e28a8426a51b108c1c783a90bad4a2e1ab8c6aa5130c541258d1296f30cdc5bc4fe3801e093408491a2994b0d0c65244a189423f8a936c24f24d94a1e1f88e4e990f05046434c1d86663072942c329029d4a069408e5507b23992941c3d71ab54a061f283f11c9149fe2a8854d143149f62f68672a4f70d8c89245e38bc6179c144526f8bca0ee25d9c5510a9a2eca59ac329064e2cd28a4cad709f62b626a5cb0b09f62c525a6c5530a9e15345a64d458a9e15344fd4b4b8afa2d2a6a0d1491a8a07340ee8d409a8b45246a381c91a9534ee9378d45038234ea937c1d30396378a13ec27d24dd49e641b828ca4ef02ac012527584960dc415f526f906e49ba7f1c24d1fc549ce2f69042a26b16f489a50f58afe43d40ad5271862a)) (q (ReplayFast.packedGroup 6 0x1394681427d80c6013c13e85f3039e3d5c0e6870b18f909f603185f3039e3d64027827d039a321213ec0630be6013c13e86010e32210c369427d80c617cc0e78f571f7a182c818804f04fa30ea300c1cf009e12bc3008f2f0da51c660e68c388c030734647427d8cc21abc5df81cd0c0231f2027c1cf00c617cc61d838f0a6615042fb804f0832105c68087191e5e210c68c84d9188240c4257866104fa1d1c06e81848e8f322418e8313044a34543568213172509f666a87830f0209f238cc1cf00c6013c20c85f719aa17cc1c787830f02329c0e48c8904fb3d943a3404f839e17dc0318fbd1876012c0278313063220dc13e871919aa326c33086030c0a182466c8ce1058231f43568297173d1c6603e80610cc206142f8427d80c640ac41b81cf0bee403c2f98c3b0096210c03e80610cc2061413e8cd5185a117c68a427d84fa18ea2fbc06308064b5a0e7c0630bee073c401871900c63ef466a8609039631f2401c1df039f018c2fb85f30316073c5f5474788ae34522fbc78300c60e3c3c085f30bee3d945ef45f780c63ef42fb87471006180c96e480383961c2a3a3cbf30c06115c5fa470b88ae32322fbc1df25bd0f2e1e58c3a8be311645fb43cb816220da10dc84309b10366693845719d1018e5f683cb0722018c5f3846904361e040c581df039632245ee8b9d01b1018e03185f1079633a22f8c0630e162fac0318cd500c632d42ed8be708d2086c027809b17ba036460586a703e600cc21b88b310663ba43e88895225e30943a1900919b217dc31181dd193617c47e48cdc8e87073463e470b83162fbc38585ed25364b7a385c70b07221e0c3c0818b0bda4a6c2eb860d039a3232385c18b0e1617b494d81cd18f11c2e02785f717ce1aa42ed870b0e86188c44a8ee91166062c04d85ed253620c23a1c39117ce11a410d878103161cec40188b90e8e1d0c6948bdd17d2036245cc3910f06151418f853b0a66062c68285ed0e7a22e4684470b80ce00fc3854bef87222f9c234821b0f060c743c08313031632f404d85ed18224a6c2eb84371912183468a822504262a62385c40d00f917c63c0877d0be240d43854be797ce33f25f6c06319d12f9e0318ce903160f2c5f385ed253632240e580e517e52f9e0c592d9039a077c0728be697d3184485b4b9d8c2a42da385cb9d0e1503663c1877d24f9018e5e4806304362f7c06c85e70f061df4359866a81b3018c10d80d917b906163c1831d06261dfc34d86a10c1e088a06ccbdf030a026c608845917fe402441881cd03be03645f34831839a30120c2ccc70d4e013c0c28d1f0bf2176c41841858bda2f7c5f48c95039632540e68bf30e76013c0e681c9194e3cbc4218d1900e631040c28d1a97d3402422c8c3297bf115c6934bdd8f061df490a4891856222425e4c06319f92f1e3188cf6971b0394212406380c62e3468f48038be2200a385c27f22ce1c2a5c6c0e503be2fea369c1cd03ba31d2300c4e51921061665e85dd1716322402f8601030a0e24299877d0efe150407c84b3187e137441786a32376182c68a8733052606b43458687178e1b4c5e44b8b8f021dfc30982b30e6127460ee8ca29087011c81340739a3e1cf469640638bce018c241807290071e043be903522ce1c0a031c063100618240e58c949007179c02787830f02062c48385d680c703945fd404f87a2018c0278837171901ce3c1877d0d7219aa027c063009e0f44039902b13a1086e2a2853301361142039c063009e2744401821b00c6013c1e8884300e62f745f58ccf07ea3342401c21b07a2200c31d809b17152f765ee8bed07b62fba5eec3df07c633b25c6c04f13a12e2e2a285330cc230ec35c84509007086c031804f0a66150413e900f1bd632b213ec30b0a660c642a086f909b21da4145421b8436018c0278f4517e633541f183df223644ec678421b809e018c10d827d17d60f841eb8bef22762fa213ec04f00c6086c1f883e507f24b6a10dcf5f17da0f946674063807e42145c68061009e039400d87830f02062c64090bb00c6333c6128cd50bce175c3018c1a80c72e3402780e5190242ec10d806300ca018400d83d10f061e04299854103162f7482285e70bae2f7c6188b8b04fa200a5c5c6250a39200e2de90bb04360c4c18e822307a20c6415f880307a632f462785b10c062e2a640c0e5171a013c1e88c3b106e30c6189831d00c20194111877f0cc21a845ef8c1f999e309460dc45b19b12f7e189831d04461dfc3508bdf18522fde22b8c3097bf1dfc350845f08b233d25c5cb8b1836072460f4b8b97be31d46488c8d09e20a6410a8b8a97bf117c0e48caa97bb32f41e98cf0971b0f4480d4803993e0724640421b8436200c66883d319d9200e1f383d5199d086e65a8cb707b632e2027c3d1009e4b5c10d404f809e0f2c0ef8cbd0e330f2c0c585f325364b7210dc18b009e2fa42f981cfa5362f9c1e581cd17e5013e1c88783063a15143c0831f0a760c4c299877f0632062c1c381cf0bb60fc42f6929b1172175c2fa860d25c2013c038806d00ce2f7c164822d17ba2f9c5fb8bf5053a086c0c28b8b171a06b4342871910054b860e783f1031617b494d83d120364b7e0e68be6839f0f2c0e78bf307a24b5e033901a8797062c2f39176839f0fbc1f583d119e234040e783cb25ae137c96ec1cb1911) (q (ReplayFast.packedGroup 6 0x16722d3c3712225065e070842081d70b9c1c140319e521662004c17b001205fc48140099862065c24580090b1a16bc2b0914d18a62e343188bf700621b4c499400986f630c41c78197171a18c42e185d30b4e30e41ab80090a6614d42b285610ac61c0c8a680310e1628cc50c8a0505be42b460e82ef132a3a8c17840318ba6170c381838f2546254c72e8e83095a370a004c357032e30c45c686310012256c16f803111a21f041be832b064e257c32f894080632e340cb8c310c62256c1ab908912a900260cb8c3106ae2e34318870b0652002451982df06fa208c46290891449002619481971862122c1ab8391071e10845c686310b92170c00d8013003e197c60281a30b5e15dc32e80b9107e304406e8201044e06f4149836d0452078418a83070f1e1c248a691bf05960df44118009118a25dc8448974801309640c1832902760d5c3bc8385071e46fc01882cb06fa208c74b88c5103205740af90b101d61b0402c87b3017e0022608c0230026304261cc9630e1628ec32f823b132d169e618819709162e3431885cf0b92169c2b28c050b5e1a942bb8c39065224ec00d801f01ae313c4bb89a70d1603146d64c4f86ae313c46887c118eb0b7c1be4c4fa1121e6434589a28b4f169c61cc2351289169e38582351351065e5fb801b07260e3c1ca8c390efa15946028c4f032e1d5c63a88030a9215dc2d3817b120e43ec0708eef1276238448c877911b224444798497027a476c3f7899f1215169e00d8c390aca169c63ac53d186616ba627cc4f171930162b2877d07260e5460245a78efa169a608cc1110f6044a629c565187f16342d74c39987e1dfc00d8c39187e16342d78563188b173c2e1866a988304fc2b38802987f31146208bf7187e173c2e4869b18a6281451d846f1e61314e369817f02f609044a44c4f8b86172431a4c4597ee28b4369817b12b1310661f85c30b9e19b41c78563072602c42284c3f8b9e170c243866a987330cc2d34b8d871e0e446188b8d083d30ce071805498632fdc4834c2d93e61c2c4a54c0582823012612cec31339306e0ea81c11c35305638589e098170d9c7ae4bf797ee302a608c38f072a3f92605c38f07220eda602c58f0a912fde0728bf697ff1d7c81f41978de22ffa01cc039032d2ffe1c78395182912ae255891097ef0e3c1c881b88b4f0e4c1ca85a697eb15fc1ad929c8e871a544bd8f4313511c2e3a185f70b571c2c1c88393072a16ac44885a50b520f4c6728ce90a9116ae385839117ea16ac68683d519c92fd638583911a220f5467445ab87220e4c1c78395076e169e2d585a70a911c2e1c8838f0e1611a41db8bf3871e16942d48cc719863ac24ffc3f1228517de3a183d10036004c03e89ff0e8617dc6b2839117e60f4c6af4bf3871e355a2fbc9ff0e860e441c7891f23aa220c2fb85a107d60f7c72645f787de17da5f7c4f90b3927fe4ff891e97d73b1461049ff88d227fa506c1870312202a45cc3391e1520862af882121051d0e4fd891f0da71b4c3a188918b5a16942d48cf919fa3ac23a1c6d3120e123473a889111721d0c4884891920e2834288889097cf0e4c1c7856909061142506c9fb123d27fe2af8bdd1d1927ee5ee86d30abe3a3245cc6d3071e22e472949d197ba167a45cc9070f0a173c2e1848f090619aa3e6c50912211c2e3e685ab0e151f361c78e528da7241c3e686d31172274428b891e93a3274448886d31172144448f49d18f0a170c2e984a70e0624ac1c786d71cb922e623691d517d51f3648386d313a211a445c89fb0f9a157c5ee84f917d927ee36984690a222f9c4fd47cd941a27fc2b487cc9173274448388b917d7220c5f586d309f2157c48f8bed8af616725f5c46917ce242a369c4690da62f9c5f589d112152fae2348391071e108472680dd08b2367a5f4c35706f91b4e369891e97cf158c3e64bdf924a11bc48546d38af61b4c5eed1d511052f2648c84fb12212efe495850312312e4e488850912551b4e2348b9312221b4c5cfc46d12152e76236847514012e4e2af859d08d20e3c1c8841f0a1224ac23a86311249274621b8fda91731f9c74d8d9309661e1a448c38f072a158444884d7112b1b4407c80d491230e3c1ca8e30906316a4401c77f0b1a3ac23e6c393071e11443a5c08d1fb51d0e25584ad01a91c2e1c78cc3198e169c75846d387260e3c1ca856909aa1144368808d179917de1c8838f07ea0f8c72343a38eca1c12047c0e501c2023c6bc427d8c82086e3228228839f16f42e2866e830b0194773405380a61f3206cc33500c715443c6406183a238ca027c0390745012e5e480631876012c0e7804f082e20dc03e806100ce19840c280d8809f018c7de821b0c26182c308804f039e03742f88742843717dc13e8063201e013c30c821b1e4227443a58b128c030cdc75a90828bef086c02780631f7a200c2fb821b009e018c2f9818b0c0117de2fb870a8c03180494d86d29007183c369421b84fa073c03185f30a661504797821a8bef17dc0e7474788063cd238cc2e31e411c2e38c81ce84fb018c2f981cf1eae3d647de827d0c2630ec02790310f060e3c3c08f650cc21abc3858bbf0e8e340c0ee8cab1e5e210c69184af18891d1e03185f3039e3d5c38cc45708b6404a385c1dd0c02115c22d8c9b19a2338461284e91122314a300ccd91a4a) (ReplayFast.packedGroup 6 0x3a2c07c883509b927a60118013071e0e542b586f119111a1e4f48c9f13da279c2bc846d0b36220c3f3814f0cbe1a1a519c84f110d0e8e63e83a3069628ca1d1cc7d07462344519ca3302de2382519c57f146531560ca8200874716442bb8c7d034a02141d186d1185e28cc4704b8d877e1182519ccc3010a242c23689332496167c05d80c5110623b474d86952152430c47343a398fa242c2bb852d0a9e11b41d1859e936718c4247841e8747153c01180131106212c74d906d12661e5474f811902aa08ae0468c54834b06941d1834b185e15cc5df865f0cba23442bb822b02aa0234485854f0b3a220c4258c5484572efc2ca81510456133c6be8e010e8707e447343a3834a31f44858cc3190a1dfc0d2813f07463ac42bb808508da167c4408a33171a3a5c3a143a38a5a15ec87281a508da26cc2cf8efd074532160b781a4983b0f446424c1186ea30425c6c13f192211b42bd80850b3e220474b8a3312f6492c7a180bb135242a411d8994946715ec236859f13f74a9c44149b38ada11b42bd80850b3e220c74d8933133a24424d3cf3d06f926169328882930715444af497788da167a4adc141192106960d284aa8f9b256c3858a32834b02141bd859503020504648865d034a123c485892b0ad616543e6846d0a3639d20d2c9070b2a2fdc41f8520810b02140d2848f0b2a147c618496982ea23820d2c1a51205075e0878b8c834b02140d285c900360dac072817903ae2fdc4a380df19a206ec6a086b70eba1e8a4a3c02300260e3c1ca82e70ece1d84089898283af02142478906834b021424785950a3230c2042c903128e02144fd85c90b86006c00981d705ca0b9c0de81a51bf625a43b48e1692d3004c2e181a50b92006c0de8c9b00fa27a469d41d79206251c04289fb0b2a170c00d801322a20cec19c81a71bf60184318851900fa27a40eb4947810a165428d89fb177e39d21d1c9771e86269a042c903128e021412bc33905ce4542042c903128e05d4011801b026232dc912817913f6170c00985d3071e0e540898257034a02141d19151067625a43b1875d1307137429684488747170c2e9838f07461da426d40859bf6172400d817500460dac0988cb7037a1dfc1c88013071e007c35d89830d2a035c030838106420214073807d0a2a107a030c1d500c125a62e785c3071e0e5477b8672928f240c0bc857b13f6170c01180130ba60e3c1ca89691956044c26e84d7183a1c1427c81a70cba37ec64f859b11061f9c67089b3130a30844a34ce1832a239a655c90302f205d400d801f194e21ec65e869501ae328c481817913f610144a280c51b49328e655893e92d3240c1b5817902ea27ec296854b0ad615a479d90e50f4a19dc4b48ca7247525a62bd85c30046004c2e9838f02261c1426d84f90b36220c74d8ca3127e25dc4bd8eb712d133763de88870b3533664408e97190533562a8854f13c219744eb4cd186d61a544c08c11044e3d84667c30722a1330e2a8854f140932f61b5923b0f4532e609f85711d6132de1b882e50e4e47bc89b4cb58ad213724fdc9fb120632b60bc88d893f72e7c32e847113f624ca655c70b12f5329e170916e994715fc48588ed1e8610ac062846d20f5327e2a9854f129d326e1c8838f091e107c31882ec992f012c8084c918efe4592647c559191b1b747574c8990f6044c26e4865a3b6219425c4c858a422fda640c2db0db20cac416906b11860be464b4c7d87260e3c2b8848918f302bc228443d88de10f2627c0af194930762e185d30cbe1c12608c6950451301681f81809793223c4c64b8d871e0e542b69294943715c4057815493130d5c4c44a19871e0e5491b4a1586960552505c57301c605524e6c2e1200d270e0d1828c937f15bc8c849bd871e0e5437f89b98ad613724c4c32523ea47ea4aac24705a21c5c15148d18efa04fc2b98eb091473acc0a6483f91b220d62b584048dc70d9415f46bd88da21f2351c90b012e239a343c94b13ce025c4c445dd86c2423a027c04f1d620c243c7813f09572364202c70b126506b62d585111859060e50c870b12a5013e255838f198e012c185877d0efe0c642e480230026174c02784a70966311c08a81190512060c397851b1a6206b436b8a3b0e2628920d6c77f0ba617243978d31072233a4011801b144213c462e81730261060e0258c710b92006c468407386ae2d2a027c4ab107e013c50a877f143617242e98a0b0e5e4b02027c83f071e331c0258c710bba0e44674830b0efe0c642e480230036174c1ca84dd03060964144810f035a0f44027872f105e20d46988f5511461af444486e318ba01cc09a82b1083a098e64a81c517f506b63be8c2d072233a41c7801b002601f44e6418383061dfc4e189bf0b92174c39792c11379060e0258c7103060e3c66385dd072233a43bf85cf0b920e14011801b0ba6098c658895507a2013c397882f080a34c43518f550bfe1af4444887518ba04d41588293192a017c0d682090d0e1a9469349558efa25544f986d913dd20fe41f8515120e25561c88ce9071e331c1e99025139920fe0258c7106160c642e4801b107e26e414488d185c61da468f81bd038e325241fc04b18e2008c009825904ce046462344ab871e331c1ca84d5095634423d9c393072a34ac69685488e1311d44ac46d391063a6c62546c19792))))) (q (q (q (ReplayFast.packedGroup 6 0x197c60a49dd86c6162c3bc86770fca1fbc74b88c502ba1e6c215852b09de2772418c8c7123e0024418889099c300242d480db00a92fce4638177123d20c64188bf280ab006c02a8eb106160c74655c04b040d30e6463891f001216942d480530036004c00f877d0cbe3ac405c805497e7231c48f817700a6002433b8bf318720d5c4ba88c90fce32ac21b890a99574a1446c4975a1b21e642c189749063231c48f800900ae20c263ccddf039634e2619c1d51c7d2f7e6558008932b13e45fb8bc7120d231e5ef88c717be265464f8ce118f219dc61948c7932a327c6708c790afa231c2cf4bdf82f2240c6708c79132a19dc5ef890a99e304046dc4cd5993e05e466a4ceda1b24ac43cc4ce5a5164a0c4b549e788da11c44f34ce1932a2e7a668c46d12e1326e7298e6307b2359263cc053188b021449d48c78ef219dc4408883118a214c3cc879305f60d5c4eb89dd0856231c23049cd86722732619cc6b06c625a260bce05039a37a2602c57d0f252f7e2a7928a945b0d746354995932a31f4029499580a6264e32e84aa9323355c6028d5e8f9b13e42848bc70f99261e79c90d88457154c0a38ca31476436438588c9132a1f9c954405387260e3c02984f9045611a44c8891f130e28b42b784510cd20234057857b13261c22516c991123e08ac5ef870b08ea28b25efc991123e261c1158469128e1c224c9c5530b3a220c3f3814f066611d44c9494787260e3c4a34991a2a6261c2b180571005261e5ef822a92b708fc4c847599842242a34fc949130e30844eb422b80a6454c11585cf0b8619b4500869f08921d642c6891e8d3f454c11585cf0b8619b433780530d3e31041a58c2f099e286a34fc22b0b9e170c33691530d3e247c232c05708c91a7e8a9822b1402256c34f8ff6980b0f5c6b5469fa2a6014c34f817f123e112428d4a018b9e170c63c866e937325643858a2c8d3f1a7c8a9877f00a6280402b89b8940308ac2e785c30cd927be0bf891e8d3f173c8a981790456170c336858d1936247a115c22b22a6310448f8449068e014c2e785c90d3e079c28d80ad194a305c103484b815a0552115d1530b9e1724668891f089228046688181180a454c1ba884b19a2247c115877f00a613e433b8391071e27bc61984230c32168495f86b09867037419d81e7186527be19d81e706ea247c224877f0b92170c31989ef034a0374619c0e119c2088a4f7c44913de187c73b4c058b9e172434f484ba2a6334448f84490b9e17244258a0186ee1a7c0f380d10f62088c81f82bd2475212e2e785c910961a7c0f3915306ea120c619877f003631141a48a011db2037c154919494033344619884b123e120c64f8c45140202ec6024a01a2a61dfc2e785c90d3e0dd41a481e70b86006c00982232022038c103484b99a2454c48f84490a3e014a232c565100508ae8a98cd1123e256402984f90cee173c2e4869f0af6079c1ba85530efe1c2c2cd8a2d1102220c334834910a6212c500842b08ca02ec111822b19c317242e1801b0026015480882069867006c6194cd19122014a655c58d0efe006c02a8caa9973272c38a8717145132ae2d48eb0991343bc87649f38b9e170c33749b3a11e43644d949b987260e3c1ca84bf097a26e24d9c35712d523ee4d9877d1985014e0298c8917ee32ac47d8483129523ee6558c8917ee1c2c47d848313e523ee004891f11f6454a655c5cf0b8619ac8a98009123e014c64dc8fb11b128ee51d870b12c5014e2e785c900a61a6a648c57d0afe25fa029c009123e112464480e502de2efc3bf85cf0b8635a40298cb911a219aa029c38f1cae00b41c88e6917ee008c00d879d02623a140298dd49913002448f85c90b860e441c79153089230c431a841e98f315bc3364bcb8046004c1c78395229a378408949478ae231e2495c56d179523ee2a9867708920214495892511f623842bf89470b3e221c44e861f0d61251e042894691f711244958085124a154c3bf85cf0b9205044ad856f0ad6242c48884790d3e15ec86481751106223448187e70f820ca48ed85fd029e1a8c4798ea311f5112622480850b9e1724644869f1e91322622480230036034491a87b0923323ec4798919059a0c9474c8c828893112404289250482240a4d7c933095632241958331135d32262bd8c85124a39044854c8587260e3c057857108a211a407e4c059206492c470494788ea2492224c36b089203ae19c80ea88930dac04281790af611241c1833b067e251c38489410f96257a4a3c36b08920e0c19f84048893008c00d8131196e05e40098113180a1124296894711c2246447d891111e648e446c4947871e0e544a384d6980b1c3c470891911f6320c09287f51db62684488922512661c2c65649b38a96327c09f8eb093530d6c4a9c12522bd1d663bf8eb106220c243d287590f1d20d64a2870b13511a1e2a9854d12a506961c8838f034a43cc1eb83a387ca35420d2c391071e391c4ff8e60810b06940428391071e0e8c41a8c0517ee321432e89b312960ca43434c05906a06942ca83910046006c1c785190c62123c2118c050b220ddc91a80dd02d930162ca808507460dec0c04835834a02141d1837b0b2a27a464288350eb23012642c391071e2fdc4d98c2c906b0e8c0d289e90a2a30b446c855309f202141c783950af611c42cd88830fce) (ReplayFast.packedGroup 6 0xca4343865d11061f9c0a7865f0d45054e343817d123e01540b78c7d049202142a587dd02a61d623eec01f12051d6648f801f0af613e42ce8881118a0e4c4708759136624ea3acc91f0af60e441c7813d21ee117c22e8dbb199a391c80285cf895224421c9ccd108da0d5487b8a0708b6423a124c91f009e0e446188bc7172639d473484571d01015634385cf0b860e4c09f88d118fa3ac412480db00aa19ca1c9c17d003e06040a08eb10efa12aa0bec5cf0b860e4c1c780090b5216b42d2817d1d621df412480db19c211443394249809e09220bec0090b5a006c0a4817c8d0f013c3438759001216a42d287dd10051d6648f868708922e4c00f89110a9a013c48189250eb2238487b80bb018a23b411f90a911cd1d6638586878d0e05dc49d8009009e0e4449288e10cfe224474a84591cd91a1e00f868712051b061b990508d0f258c48f86c10d0e24ea360c54d1a8a2844334895a8d0f258c00f8687030215cc48f8c910eb22fc42cf84f912b211a44a74687924a247c0b78687127615f41ab86c1218a22024b1c91f12c649fc00f89e3182a277c4a4816f184e25aa4b1c96312cf05bc2554963923e007c0c08925192224cc1958e41190a242a4afc58d0f41253e1c783910842253c1c9859f173a03842284759910223143ac494f9a8a25143434947939628ea47dc8fb173e167a4a2c483128d24fe2478bc6906b0ca45f44759803e240c49291cd12751c2e0278f48834b0dc43d3401f82f21d644a7817f123e05d40d28c910b3e22044628997003e24fc4a2870b147625ec62b8b7d106925163ac894f02fe247c0ba81a51922167c4408853118a265c00f804f0cd225144bf897118ae259c7b980bb137925163ac894f02fe247c0ba81a51922167c4408e97132e257c7a1894492bf1d644a7817f123e069400f8b7d1275251646289ad0cfe33b249fc759129e05fc48f8175034a32442cf8881118a265c00f8963127e315c5be8944834b06944a7c01f02fe247c2a885530a9e05e44a7866912bd069602781a50aee3cea0d2c75902fe247c2cf88811d2e0dac224801f0676013c0cb81a507060acc4b489831e8623b23acc759003e05fc48f8b9d02f219a423a89b89397405441a49bd8cfe41fa4cdc5530b3d231e1b288c6932f1d64492483986c220e24c9c36b1db1260e1b38eca92eb02b410348f3918a014a44dc48f1a0d1f3683b89d703be38123acc1790956197c00fccad02fe247c00f87cd0af60dec2448cd508d2226c2cd88830fce1d64473489b803e1f3424789588f9b239c0bf891f195a154c3e6801f080a226c44187e70b860e44009838f06664aa40a680f9137a069c3ac8483120e03940fc8d3f1bf20f646fa489b803e11a40bf8e8d123d1f360bf891f003e27cc241857b02fe247c0bc8687003e11a44ac859b11061f9c46c89070f9a226c60e856f232223ca4acc4f91861231e17090209137476c488487d8dae4aaa418c90b11ce21f449947cd91ce1f2c49947c5913607440ea81c11c111ee63188772845720b4281907c834b013c65e419786d61e8a00fc01f11cd060e4b190151289014e49d901511d9007e0d2801f02fe247c1c9838f00a611447a387b90a9615c42b7857b03061f343e2859c80a7023402981a502fe247c1c8838f02f2065c4ac85530af64aa43f3888301c22fbc2104197834a0e441c7819702fe247c042801f0cba05e451d80130b86068c27c80db045616846fd88811d2e23141c880e102ea328c44f90d908be074c6ac422b82fe247c042801f0cba05e400985c3034602341c880e102ea08ac22b845b1b1a074c699422b9476328c1b1908f0456260a3d9c335230d1d0e5128a290aa249ea029c17f123e11d435385cf0b86007c33687b901c20e441c781a5084617242e1801b0026068c31a8053245206f20d2c907003e1d0c0bf891f009e17242e1883102f2069431984490f6615bc4dc8f3314751ece3a18831034a2fdc2e785c30cda0cfc46341a58f660692463c5c9225920c600f874301c21ee61c9838f140211423d9c17f08e2247a3a1c74302fe247c23887430f6603843dc874317ee13e40bf891f003e19741c9838f08a2152c2bd85990f8b220c74d89330f1a420c19a89408f73251c00f47b387220e3c64d4743803e19740bc8c2c8e07258c5038c21132d007e38181790026170c0d18dfb003e02e43a18d7a8e0705fc5cf891e8be315f42a883350b6b1ee43c6456787ba0fdc6a74249849217c467a845f185109260278391183d05f602783910f8a16d41248cf282e732e44e58a370e362882029d2911bf5013e463891f00a605f44cd8173118e247c0298567027e20c475887b30f0a00242e183910ba60e3c0278cc719d233f41e9870313a505ce463891f00a605cc4ba88310f661e14463891f00a6159c62080090b86174c2d589f7009e1c0e28885170e0525d61ab87b31062231c48f80530ace19dc02786d11ae222dc46289749063231c48f85a500111ece49988c7123e014c00485a511a1013e02787b280a7014c4c9883093af074c0e081d51a8d20c641888c713dd266e463891f0922014a418c8311336253c2af8c391409266e418855b0aba30e44af483190622524463891f00a6275c34a899b02ee25ac7a187f30fce1a7c32f89e11ed62f7a4ebc83117e625ac4f18053129204ec4eb89dd0d3e)) (q (ReplayFast.packedGroup 6 0xe3a397c60b0c82046a385c72717f91c260368f0c8e0b1904306838e8e07145c318876a8df73a7c18283031e5a1e8c34884488deb15342ce40819b2602044c546d5892e15e427a46a38afe496c2cd46438e6a3fc439740878c86021c21940098012364234fc00919bd1a1e0048ef08d0b002490545ff80123e6a2fdc00917ad17de00491988bbf002436a45d7801246722e9c0091941173e00486f481a7002406945c98012347218dc0090635170e00487da8b570024826454b801232722a0c009217114ce004883a89cb002460044b3801244fa153c009054d12b600490b68957002463b449b801231ba24cc00918e51196004910e8893002488244058012445a1cdc00922050e560048efa813f002404f439380123db21c8c0090df5046e004811a871f00242eb40258012009218cc3191b4e1164733431988ae116c6d0431385c63c7a148c5510afa16d2124c8c5202906167618c0882fb0b348eb405f8c12431a02ec55f22c500de0258c71071e0c6467483911a3e0614623805d198e177c1248d1107aa00dc4178f5502fa325402f8f691f1e0e4c1898d3082fb0e3c18c8ce90722347c1248d11030a311c0258c7100ba331c2ef83d5006e20bc7aa829117f612b42a0853309ae3e4c7e48c5d02fa2eea148c2cb009631c40e28f79192a34c40248b8a84930e4468f838f0ed201740c2804b18e214cc2a081c1192a18247c284dd0a3901761c88d1f071e012c638805d18a218241ca405d80120c6467483911a3e0e3c2f28fd31a6217fc0c28c47009631c43c187811a221394124805d13d621042eb82910c1232540e2805f17f601041638c5d053a3eba124cd11063233a40258c7104920e560e08c9486271e043bf831287271d7c3b48d3109ca344202ecf69078a325402e8f9318b90e4602581d518e10c660258c710632347c0e3839086330614623838f009631c41858533063215043038f851a5a0a3c1338393198e137425989b50bc245da1c9c009188e012c6388d2d04ce0c64185828f0f061e0429985410bca31442eb8d1109b212bc4da43919f1632521c7ccb10096074463843138c0a1cba124c009031a1e0c3c083e107aa347c66386090bca175a0ebc5bd0e5d06160258c7103a607045fd8185192906b602b8ea283071e743974173862a0c1c14340a78012028493b409d8012029c04e416ba2922b6a0b4c0090bda44fa0a9c00f0fc1021655992d11569015680a8e931e85014e16591de809f0ca42fe40238e2642c200fc8231319004e2a98bf11e7a20d2004c01f009e0154004817702de004c01180d106e63be40a985f700a627a44f04053801205dc48f816f00aa004c2bd808509f2008c068804f06e63be40a985530b3a220c3f38053071e0e5474580f909ba1bc42024153803e252411d89408047004c02a80850a2a13e40048177123e05bc38580230306252c4678471247d008e04284f9001205dc48f857b0aa643fc01140858026014c004816f00aa0e3c1ca8bcb09ad008e004816f00aa004c38589e9128d004e0048177123e1c2c2bd816f010a2efc0118881002623ca011c5a10b3a154c64f865d0e11004e027800900a60504042877d1d6205ac0b48ef900aa05dc3858167123e15ec0b785c30722008c009838f072a054c43d811309ae147c4f98be70906089c070914b0845054e44687c111061f9c44088c5009e3be42e485d30e5e007c32e869f0e0608a41ab90b1062a05cc16182cb06fa20d41938940810b259c0044053801201540b7883e803703441b98ef88013006c3bf8055003e013c004813f188215b4758891f010a11242bb8bbf00a625145ce85a111023a5c48188e1124a0d547a1823f02be23b447380bb2151014e02989068013006c02a801f0302002423281ac80a7006c5fb85ab123e112428f401b91c2015400f804f0036054c27c8053123e06042c9813f0ada2344758874306260c7405d80c50452268a029c5110b5627b200dc15300aa006c48f85110b56241a00dc58502a613e4011801b0262015400f85950302164c09f856d11a23ac412481d70a2a26bc63e8cc313ce167444088c50fba24ec02988311fbe2462124c5c90722174c3978ce918ba05f62788d3082a7015400f85c30ba6002448f81810b26286449588d1021e1c144d7893f186101563438055091e241c0a980550d0e123c0be8c1d0726122448f857b1a8a11a44ac859b0fba092446c439382a60154011801306961e5408c8a0a870b0b8c7f44153926605f448f86870af601542448d4508d2123c4ac859b11064a9c3ee40558d0e05f448f839b00aa1f742bd927f0b3a220c74d893302fa247c93f922080ab007c48186870cba01540be891f003e054c0c08169173e369402783911cc6117c73c4153870a1a1c0be891f0cba15ec6a2839b0b3a2204042801f02de0e4c0a98ce50ef2126487b88e089330e441c7845d08be332472385cf10390e16343865d121605f448f86870736015400f804f0722008c009846d070a04540c08dbf1b7605a422f8d7e873726545c94385922205f448f86870cba35142bd846d0b3e05bc0a9928b0d0a220446290b10bf61de42158391070a0e3c46988e1027a43dc40e80c3017e117c24d84990736391a0a9c68702fa311448f40558fba1a1c02a8153095619742a586a30492054c46c46a382fa247c2bd88fa8493) (q (ReplayFast.packedGroup 6 0x214474741c5a1da322473b83f11ac9070e0e18e0d1be207146a641658ac205924f0d061256d277e1b9889493bb424c86f87a08377190435d418b831600940f68393203206ea444c0e91f8a22224e9c5f31085273e3918253058527062b586f10cae192c3c7876b060a18947b7838e9357156c215852a82cb14440b249a7801e002c09a4999807e3f6249bc3570afa4832030c0611bf521061b681e7044606bc3be83491082027c0a191e690830d243be836d03ce015c7918840925f0b6c0c74911a54e1fca37dc9110de21bea495c36d062a094c47642a1864a0a822ebc2e30bad1b5627d86d483ff012c0ff48e186b62382011c57d004524860808c8e921b050484048fb87d227fa15bc30d056d23be3598bc491d30cec8aa48e386ea23ea18dc30f0635021e22280868d8f012c630433380962f8a0fac33303e90aa61b682a88c93050c324419183221b1a150c2cd054123761a3922e91ab0dd48d545d786da175a45dc30d25112246192910c802300448e24731809644aa2d5c2e30b551a767de90368bab012c65945d18692405a2e5c2e511750c6e18e831a86ff0cfc1b5821484c3094c367421591223cea105d0791e524ada0c7c9a70b3906363f08880825f238c2e885cb031a063c0c8818b11ba082c19d820700ae2354130865f112a1a741bf8365025e036c108c2151b5a0844710412f8676015c46a818f0316172c2ea89ab133225d409787311219098619d818f0316081c056833b031e062c103808d04c123560c781910efe0dac190420b91ba238c10588fe84c323547ed892e8417082c13048958efa485a130c8e904722482105c8e90cbe062c0c78975125e0d4c46a8329027606340c587772106180445b88c105961efc44a8d9311de096c1308819041637a246ec8dd11c606340c7818b11fe0cec4ab8c0a91bb238c0c7818b12ea2354194892b126e23724b0c3750641255e06d8206926f062c0c78975048206340c8835512c21dfc49b837512ae088c2c480bb02be3a5c4ca882314560df41a481c903a2317c190496193a609044e08a2f12c2263432f882523aa28e24bac34712e927060c6818b05a607240e882d9139e318462f8ea31381274e0c6818b12d207240e88de892d325a44c649cb981a227a4dec55d22c526e60e081d51c3d26d6387890a926f06340c7893693670ca42ae814c935f13ec92c493786ea24da4d6c33705a60df24d2c50117b5268e4629296932f0d5c3004995a3aa1fca44ac341112925fe1478767050d25ee24b879c912b06440c58289112a0a1a4b8c7c110690da6389836892d71634242496990463a5c462894492cf0cac64c878a92c715444adc32b05b62f2441649599dc24aca4a7c50324b1252e2a78976929315448364947a2e20df2470c12511c1251644f91b721b125063f28c208deb142437a493f88d2039a49dce9b21b924de34a8224926715442ce492b831a063c1b98378924b1d8481f49198ae6285248ac57f066a390200cc01906ce23a411788e2921b06340c589a50e2a0b5c70581c11bdd083e4628819041e1e6210ac2150426365a47bc8192311006600c818d031632540e08c708033015c00c8eb886f3034411140219bc607346fe401986720634008801903160e043e288ef06f205d407280dd00fa103c48682cf004223da486c90d0316362c6fd4379867223bc1c0818d0316243463c81c903b634da010c019004204c41bc490d832a238a371d1d523b1122e2458d0686f306340c886e286d3160c96990b084cf158428985ae842f11fc2d74165891616ba097c92511de24ac48c893304ce23fc1a888d5065e04ec123892b0042063400c8165126e0ddc1ba812f11ba23a410b890d1d3e24bc3bb8915024a320c3f9880b0416371210bd2391229059613388ff11aa091c495818d02ca23a41b988dd042e24bc74f890d04da1b4484d8180842f162c1a8832f23fe1f1c8fb8e0c82cb1e44133820906f2059446a892b004200444928113042e24bc46a892b0042004449281131d3e24340808db684cf2354495802100222494089818d003224ec1b4836706d604bc4748937042e24bc912890d020206ac6d942178ef20cbc09d8247031a062c6db8e0d1be23724133829d042e1e1a49dc919126732c475c492b859e249447749198022008409f8925022624ac47780210032050448c812f195e06340c5893304c2312414a8c5e926730dc14a8c34925723dc48cc3110282063400c802103222462492c011004206440c58289050e1be408a491f8b1a439248cc131057d244639287210891242e166923289a3152c2684907859a489a481c46f20fd23ee34a87a891e7165423a903315f523b611484b30445239e23a80fc8e0b0e3c3828603083d1ffe09282d10e2e0d6c3ff48e189fe45823e3c7c702b923662b083a71dde144429f84d691a71ddc2ab880c91a31c9434c92bc914719dc7fe48918e5e1e92432c5790de902d61a58573021a02d22cdc4fb092e166c25ccfc1097105a60f381689083079c41fcef902d3088c0b4820690770ca44518834906328cc21c482f8fce3a6c6c98ea70f15200e1a2878e8fc33a5c7a147dd8b1a15943d2872f0f4d1f6e95a8f428f3b1564080886484070ac40db41ff83fe080c19047598f1e14b429a87a51d7214ca255c5c505c6092c2e385bd09551d0e8ab86650ca6) (ReplayFast.packedGroup 6 0x257a42ac355006a24f448b43118bfa08fc1be82db047223e447288f1035a23aa01ac929006a24242b1848710aa13e461f8311127121561c6838902ee237c18889390e1623e448b858f8b0a2eea274cf3709e90c460bd88d702ee237c18889230b161de401a890902760e341c5865d1262157c21dc81b1182420a188c6d7120a11cc188443989d23022188c58707120e2c42a4035806a248c0bb84390b1a43944b2896d11be23ac2358310887310ec01a84350dae217c2b0843912ba27d44b9858f12de16bc4be8a350aee289c09e850508d633ac4a04973806a25742488a3092df15842d785370de24b2482584d892bb257421c858f006a2f5446f458f90be158421d858e92bb12445e5493d8a0a28ca21cc17712721b5c482846b127a21244ae8387071610e249ec77912ba0e341c58bc5127925762ae855b02f6257249ec779071a0e2c4bc855b0b0e05ec40e813b127925461c3838d18961b7c7ad485f82ee24e442f890f11be162c4658329027615543bc8035071a0e2c40e87e5116e26cc25789410f1624c242fc035124624e442f897312de05ec4a8496f8b1604f43bc838d07161574194881d0fca22dc610898f0cbe434c50b485f927215541c683870ef20e2c46f813d0b16207442f84b50da222dc3f280352442281a21dc96f1272232c5e58bc70cbe1b5c472843b120925961a9835512c910ee2ae83870716025c61087eb109e11ac21d4bc782f613e41c68389122e24c446b87770ab604ec0bb88df0b0a2f1c51d8bfd10d21c3c2794bc786aa23e42c28125178d2f2e01a8922978b04f42c5881c92df25bc5f14a07924624c432f8c2f11ca308446b496f82f625bc503855d0aaa2542503c96f0b1604f43bc84f9070e0e341c5881d0fca208c42f890f11ae245c8ed84b5096e308441a911f11e21b4407c88e50596281c47c496f89f2144c3cec79d125100d601a8147119500d636b8035120911de4dd9191143d00d623b8be30b1200d24b6c6d7120900d646b8be30aba055c21a8035027a0e1c1c6838b179616b467d48218ef20e341c5858717890c460628bd6806b208448488cb126200d44b7858912d900d662980e506221b5c1c38389006a39346ab8f8b03963842188c31106121f725e5c81d109210e24b7c779127125b62ae813d071a0e2c40d881d119e21245e590d9127125361ba87dc90431b5c410894d027a0e341c58589213d20861c3838b12da25bc49e847710412f8e0bb88de8daf05dc36b458f8b1e16ba3cec3571466245a36ec6dd0f3928ce1c683890b061c4c8c690888e970e9c51986d125961d2c7a34bc981f2234e04691b28daf237c46986d7179212346294bdf86961f725ebc38907161624783815e979324e40bf88d317922424334865d1246240411f88e49793234c5e48bd58b161de409e8941871a0e2c46589230aba197c40e894111c92f2e1c3838b0d5a10e25e4c58b07120e2c5e4485590aa47325e4c46f214e215633f8854978f04f41c6838b0a561fec0ae4bc386562632469c58912622f1c09e88d31785085e2b18216978f05fc4804bc5a0be422a4a6c55f0ab625325e1c38d0716427a5dfc38d07122eee09284f510de1fec6414a398e2e0d6c0928b9691a7157c465c17b11ad217651c886d256d1b5e09e84f90a2e144448b8929121e161447088f910ba24c42ab86d690bb161409e838d07122eec27988691db6234c465855911ae0d2c42e92b712712eee387871317fa24e242ec3710fb91b5e1c3838d07161ddc36b905d10b9234e1c5838d11a624c42b28861070e12d436886dd100623c25cfc7f31e8505460a892230231008660d8020973b18241c7428781a605b20fecca5021e0d0c8c581fd050d2e6e37f8ebc9733092c81d828e97272e4c72c83d91cd52e4e1f883e51c99272e74b88c513952e2e4c087250e4212b251dc38b071a203251cc5250a461c4c2794a37866e03f2519c56901aa1e1c07c88c122323d32517c651071d28ae3188481085128a616a82d11555288655c82cd15bd13065cc8b9b17861b7c5ea40358aca314c51088af001a13043c78349228a00d2260c58d0efe43a42604a2587da0f541f78e3f1c5e4b546a64a21888e497a50cc357065621cc2a8837d0e8a1d248309296842b0dac19f856f042928564d382c69423387414e8dd4941707b40454a078496499a502c2d315a528061868eba93ff0dd476549f781a2089a4e0c71b00e5006600c89c08df7006437d48418032210210ac01904290dfe00c837e89a30064268470580321c12397c0190e5d1d0e00c87428fbb00643ee44ab803212aa04ec0190139029e00c80a68013006400449f380324a324f7c01919a51a1600c86848bff00642ff45fb803217ea2fbc0190bed177e00c85de8baf00642eb45d38032174a2e7c0190b9d034e00c80d28b8700642e145ab803216aa2a5c0190a95150600c85408a67006429944e580321392256c0190959126e00c849a8933006424c44b1803212c2232c01908c9112600c8448880b0064202439b80320e6a1cac0190729027e00c809e872300641c8411b8032046a1c7c019071d009600c802493db07fc0d142bb85761e3a4f5cabf13d329ec1188a9291ff074c6a4412f839634fa00cc12f13d20062097c8ff047604ba4f4c1f3025d279e2a8850d0af611c483e882c838f39ac0e38e1493c7)))) (q (q (ReplayFast.packedGroup 6 0x15bc50e87e313f90e1e17b81270af6000c3bb8386887740fc00043fba16a00021c3c1270aa604ec1c6838b0d7a401217bc2f7024e245c49885790df60e1c3f18922870f00d400080cd1d3e42d4004887b064627144ea817d13610bf645b90d285ef000c19b8777024e154c09d838d0716245c2bc9005103a0fec27c85010fca220445b80f9120a262c2cf808d08d2434c8d98908806b000c093855302760e341c58823070e20943f38003024e0bf44148851006a13e417b42fd9052214417e438792621ddc2bd881c85fb049c00186bd05ef2f6c48b40018002237a179c57b024d0336000817511bd000600181270aa6000417982fd01990bce093857f0006154c09d838d07160bcc17b8001024e285c27d8a2285fb1ddc49842f785ee1ddc1c342f7800604ec1c5838d024e154c2bf881b11820bf417b86d10f0e0e1e000893085fb049c2bf800101f20fec49842f789f2136c001813b07160e3409385530afe206c460800121060bdc50183a713e2140451142f7800604ec09385530afe28ec441897685e71ddc21d400785e624e2000c1270002001c35e40358de215ac00181270aa63a7c1818323029a03e426d84d90bd614dc3d287a70c8214ca000c001000f12dc0ab89290006051c01a92250301000600181270aa6033417b857f0b3a220c3f3814d10c2220443384b70f0a0bcc2dc838d0b6e0e2417e8bbf247a1c7445387d9114200048ed890e8003000c09385530b720e1c0038001071a16cc08186e109690bf600181270aa60e2417e8a1f232223ac6738d0f07fe3c5a25bc003024e154c39d84cb096e033401a851b1a1d132e0ab8003024e154c0a380350a56033426581808a571b5c09344cb8ad60e1c7898cc50996343a179c7450006235c179922511f20cdc49842f3871a0e2c0938003221623242be82f30f2e1c3c46b87450aa61de409d900509f214ac3f7890f23b6141c478890505ce1ee4410892285e7000c0938553071a0e2c3bc813b0afa401417986bd11f3000c093855311ae1d142be838d07161de409d881b1182489447c48d78006049c2a9838d0716442c44189292566245a3a2c901024e15f40018553071a0e2c88588830b3e1de409d900509f2206c460882511920ca41ab929706fa1e6438782cb0e8a1ab4494892311ae23e63c6893091af1dbc3b986e50c4a1122295c003024e154c09d838d07161de42be852a91973bd41e7806d0f6122ae2fd876d0c5647941c7486b8e4e432c29b88ab10d63dfa455c253203d0bf650482fd137521be3be9191068a1bcc297852d0cae192c3ac8533061a1b3c3d0886b8d22112217ec1270006476c08087e910c60bf2434c2e122d90fee001813b071a0e2c1fd4855839e3e72425c2530ba520c62b5878f060a198c328854b09a23dbc2e94817865204942c287c68e830dc439587a88e7f1cfc3c54299868e212a001c12711ae000c35e8741053243ac49847e3870e0e2c2a784791062308a3cec3a709064b2c2284741800624a436bc503122d1af648784fb122d0a6614c85510eee0e341c5813d0afe207445b922102f2240225bc4b7143e142450444b78a0613ec50942fd870e0e342a684b68007000c48b42f58af61af20b8c351031d049e01a891c819b0e341c5813d0afe4012064c0cd01920092001c035123a235c001854d0aa2243c498812721d624a2093c035123a000c2a6890f0a9e24242a889310cc60e1c1c48c2f10f6194437588f1071e049c46f885d127205c438b88f909a2183473484cb1c9905c601a891d071a0e2491e886f102e1ffc47c872d09a218347374127806a2474001855112621cec8c789390f3a05c44804003806a24741c4838d00061c3c093429982de237a001c035123a0e241c68003024f48f476d888524ad000e00189310532049c49c4299806a24742bc87790dae24a41a58035123a3a7c42a4127806a24742bc838d0712463c46f812706e22eec47c4127806a24743d18677024e00d448e847508da248c32e8908824f0e241c58cdd08c1000e00188f9006a24742bc838d071221ac27a81250532237c0b882fd1201000e4348777006a24742bc838d07160a4c46589590eee00d448e85b9000e000c1c685b70716055c09381710fc6167480289011156220c17a82fd0e3a3a6c3a0878a90d700d4435891c919700d4465891c90d31ddc01a891d0af20e1c1c683890dae1c6c49488f912ca243c4a888f106860b8c4a0811d0daa21a443084b7096a03e436890a29283092c01a891d05860dbc4a088de92cb00d448e86d71252304c478895d86620a424a0c38d071625024acc8df128304f480242fd8aa20cac17e493d8aa2256441648eb870e0e341c58cc51982401217ec38d0716063c17d82fd2009239611f898e91970e241c68579253121ae76d88850b39217e2c882148ecf1d9c3c74855806a0e1c1c68389071640146608d0b19c60ffc28c4847871a0e2491e8ee510c90a960d582a48daf1b5c17d8a328daf1de41c683890716160c389886a806b05fc01a44f3a1b2116c44f4035806a24021fdcd930abe3f9a188d1270c6500d636b890502ee237c4658311006a141448b4311806a1b5c279892306520d541fd8037108e1f0418843fb870e0e2430e847307f513ce42a8939123e245c2c4838d07120e2c4758f43018a1fdc3fa87bd1db6119c27986770e1e) (ReplayFast.packedGroup 6 0x15f40188792991f0cdc7ca80f91f4e0a2a5a9cc8f16a5324619a86bc991f48945a64c8982f2292a642c55118fb45fc7a14c798d1611c46354c7784662c8a4a5c57b1dc6252a639c67f154131c653990c314b531be3078fa298c71c0408891ac98c32a248618b2298bf0cfc379865f01d60b9c186917a96eb2a5c2868aa296832d046108b7498af2bcc1cc8b0c98a7189c35d4c5186c22972624c881188f15ec4a54b9b9f222bbc2848ae6816f0d1c05b481786b6205a3cec5690f3927b61a28b9a93571ddc4d5459b8bda27b2141c5790b3509d6141827490cb13ec4324c458af612d20fec31503f9060e305818294770c9451d44ab86da12aa371c3290dc5251e19489468b3715342cd47058c821c123e3c3550f8d26b61a889ac9883013c51e4c3988e22b9261bc5510656063a5c8c35306ae2e4261ac5530652063a5d5c46d08e22eaa618d0c314f930b61a2839b0f1d30a62368ad4983f29646108a8e96f730845bd4c1d815a3292295c54f0a55306e1188a5a982b08e45374a3186be28c2606c231151930061188a8897f705bc5a94bf994ee29045f58aa497ef29dc6108a4097e708c45474bef954247345534be784722c925f1ca9904722bea5ebc23916412f5611c8a52834f00c480a40478bfe2462021c1a7008e010c48c4bd1866e1af25e7ce1d038238020e4c1c91c1a072c6a641c983b607225e5ce171bf528ae2a78a2a8bbb1a042ee4bc78bf61dc25b4c1df0396387a17fc1df03a6381205bc2ff016e2da21d5c3ab08452f161b28888977b153c2a68bbc977f2b2c5839227156d2eee20f8427008217ba5d2c1e70676421a5d1c36703ce0cec5a7827d0cd52e4e0a18edc8d4b1aec0dd86a48827104c6b441c9839235225b4c20710862d3e2f68206968f22244fa4a3b86620cbc5a34a359d9a4862519c3f907da354235ac3370d6928c60628a08945711e441c46b591921ad4467418d831a3a3a514c41f0082109a513c6bb0c4a12b2511c32b1405288614591c31e95287e16f818e93931c044e445298a521bd250ec2cb1319277e0f389de942f0ef402083b68727220c44687c1121d02961c980a5004925863bf81e712c1284e1aa91f8941f02ec504c57f249127f650489fd157d28264fe8acd05b62aa2503d00913f1280e1ab88811da622324feca29144127e612582c893eb199c32a838e87270e4c01249f188620e524edc5d5040d09d60258274874743cc47d83a31c8d27662a8854f15fd275656882cd1579109678e803d084918be314862f071d0a1e1b9828693232e4c4c849c987620e921c9c3931d49271e2a6854f15e9271656b8c4b15c103be0778918937b003408c891882fb0c940be49bb84a222524dbc36d112926ce2a6854f16d126c636c86df161123fe47f8de8931f021c2a44827810e209a4c2c54b130125f600b800b023125e605d827c92ef415456340ef827e079c0a880ef112925ce00e80ef205d25c692a8b0e92db2c4c16d8ab292cb08cc54240f381e6088a4acc9810e4a1c8422449518cca14ca4a0c533257924e61288024926319943a191570ba61c9495e49298e42174a491c5530a9e2d3a48ec6650ca60e3a409c813009d245e5e88bcf1745243e19591cf131924267db922085730ae436591a8920b220c44691cf12e1240e197814e90eb17047eb47af8ede1ebc3ba47b58f6a21d2480c5510b3e3b8486148f98fe23d0a478c61f05ba1d52026c3ab0099155e2ab922091d70d5c1a88ba491131e04791400180022222040c001010116ee00085ba91cb00048f547b780021eda43ac00110e91ed600087b491bf07a42fb48d79dea27ca465c61d0ea5229e28b91729143158c23f8517187d21861d385151455213657488498a0e2c0a069c25101a5190e67f8642908f1d2c92048218662390240dc55316b51f8e1258c0687130b841c447df9bce44923e4c72512bd0a7e3f987f51016205414f47458b121d123d5c3490fb91d261938849109a20644088c628e8b1a0c0628f431e0a240a38ec57d08da10ac7a180c50d1641ea370c825009d03ce07986108daf0bc416243fb8aa20fea35ed0671dc21bd2308c06f026916e63058f9c8b6f481444145b3893608a2295c46d0d164a2a265c475096f19fc94544b588ea1f2a1c5c7e71d360e2a23bc35f08ea03143e4443b9046220445b837d12661d244a443fba1863b844bb438d86be3d0c3f98e9704bf097c90e438b80020cdc2af8d93029e434c074802f0f550a6e1b18779027a3a5c462829b10310e2619c824b180e00d21c3c32b20ae1fb42fe42f783ce0db48608cff036212b2179c8b7210504a64c28c22824f15741b189bd17f24a12066c0010db2016475b80d5118203a407f87bf0252262c79f87de806b1fcc4648c0923821c3c08e88c6800715a405383b31e990006000852b0005001e30888ca800700d44944001824e15ec00380010006049c2a9813b071a0e241c590051e9240fc673860b119500d600382f7019a049c1fd843b0e1e0bcc01a89d9096e276a179c127138e12dc4e4403580060ca41c3843b0e1e0bdc01a812723ae0b3423b84b7136e285c179886f141d0bce1c382f7024e10ec3878003065200d48eb82cd08ee12dc50b88e5024e10ec3878477096e0bcc17b84b50cd227e225bc4fb108d12d63f1812688ef0bcc1c3873b024e288c4dd847710de)) (q (ReplayFast.packedGroup 6 0xb5c56f4c699ca61ab43578e5b0c0639621cfce291aea10dc71b428583ce16b424680e501be038c103828518d247c40dc839f209131a67148e3b1a9a31a46db4ba39746056a696ca9514822a4c548890715352e8e2b285d106922534276c1ad04721d1453141ad84822a520adcd2d15f22c740d6815b150e118e5f5817914a1056e0d681791a5a2c745288b1915f2420c7ed808d116e06b40ba8a6d1a62214c74b8d2d035a05d4536813d163a1ddc57c855b16322e8c05d842b08de1624231881d02b613b45874d318e8a2a7a696c17f035934ae5478beb14b134a60d58a7a9a473d0c5504d1982f6291a0d6c1ad15c2251e1208b2287fb08fc54641ad87fa06b445fc241163106b61fe81ad04822bea445c0e90101211611f8a80835b222c1fe8845035a22fa487c6d905b6251a45fc177048229ba0d6c1ad048222fa0d6c70b035a09044e541ad8ab61dfc1208b2112b606b455b484587fa09044228d08917f2a245f5817b14a52116565817b14a6346458844d782ee2972254c13f068e25821fecadb15ba05ec5238d2515aa156c19b908311821efc0a688bf109e22f43dd8845116e04ec3bb80f90b1210ac2379099103a0e5c24a84a915ae158426e84d70da213e4289851115be2b6456983bf0c3a0ff40ed87549117222c487817b15b5243e120888b02f62c62445c88b15c60904592488b9116243c691824115c1349e0bb8a729a47090456d8ad5148e420c5f588b714fa348c692c17714c5348e4628fdf21b62a5268fc17714cd243e4458afb1632243c684c17714dd243e5918a5317d62a2456e890f156e34244e5c2351541243e68f8aa1121e272c411490f86ae47fc86c890f0fe64a8268fcfdf10460b645e14d099fbe208c18f8bc305be2c82445c88b1a1205dc58f4d09911634240bb8b1c9a13222c684817714a13426684908311861f0441a817720dd34260bb8ada9117222c6838d091a3b2c5468acd15165534266848acb1a37090455f4d099a122c5c52c8d19932a320a68ad11f159d342688f89bd15b1341e5378ca98482298a4dec55b12130cac484488b95fe2b545808a4b15861cfc53346498cae197c2b9864b069604fc3bf83710786261432447b5a07e26f439a45cb9efe1a4434a8cb71f46172a34fc55124410f0e3258c2d03fb16f41e1409d994a036c11381af03fa027415884a087871a4426843c187820f0c3da45a78496066c1a0869e88371c9c65485a70c1e092c0a083710efe106a322c695111507fe37f8645051207fc74e4b9786b61c5c5cb4d0583da00923f1c2e30fc533d605d883e999f174c0cb49bd9e921a345ec903f06ee05043bf86cb0cbe0c840f8808919e9192626886910c921a1422488891c0626f40f84a198c0a32c2439c99312b20bb2121c24b06e21c9c7bf824305c62604346869111561464439488b9822222c66744c9868a1bcc171824b22f50dbe28a8a1884eb0d040a0836f05c6092c85191c305123f447e5827509321322681c7f9119e467a680c6f923d92e565c28231172926163258657130933f68c2854a91c71644471869501a227dc15e87b099f70ddc07987b08c230ddc0a0877f03ce3ea40688ea30f6218441114cf98cb6170a67bc695003533d666b87b093db092c08789ed194933ce19c813302a6092c17091c699db15ec1fd4ceb8da215ac7894ce983a638020f4c19b03d11d661a0877f0de6199432987588d0f1dfc1ba8fa903ce0d0460890910196015c04f913d0d0d28c62368a308573079c19d836b0efe1a544ff88090f462e2c15c89608d3f3a6c3f38eaa83d31dfc1a08c8703d20dc412581411fa2281c14786ef0e021a7c2a586911951281e08881090bee03243d8419b8efe0d0464381e906e2092c0a08fd1033606642a585f71952281c3d84cab8c16190a46fc34103ce32ac48644eb84960dbc0a0889503d20d047e884ea8993237c2644ce78de645ea4c1c1b1130513ae17186f31f96470c24c85f720410bee3bc842b0cfe3afc845846109d60bec4064ce580f2039a64fc4f90031286600c86570c961262439c77305860b043128fa28e7f0cac2b6cfb721050c7e2d5831f035910ee19583570afa21cc50c843b104a231474d873f252d05560f683070ada055464f80cf0729033675b88b71d2e4704066889e927724ec4414ce3948e319453e4ce1892a207266fc23f14b533760bc8a3c998708fc6614cd59516308452a4cd38596477c53d4cd1847e280c5654ccd951230845294cc98b2a32cc0c04cc7948e420c5704cc58652280a661d221151933061b68f66997f123c31881bb24d132e62478c538d26314a335ccb90cd532f60d9822699730d1c0f380ad169d25d60f38974996711943498625036232c611380df0d7532be1b6813f068e079c0568b4f195b2224256849b1fc1043608681071273032c067802481df24e40774ca38ae6073c61640ef86961df41b6813f015a3a8c077493986da04fc0f38841112a02cc06580cf127132861cc9098973322dc86140478efa04fc1a5836d04960c840f68f63036206bc1cd80470bfe195c5cc483f86da04fc1a381e7015a222441f4c9f86da089c8848c9d835e0e525f0cbe104ea25d264dc0bb10812dee171901c96932dec5a44c99a49a1fca26dcfa90cca015c65f8cff013e033c47642fd866e0bf21d6c3ad09b5325690491d28f27) (q (ReplayFast.packedGroup 6 0x233c44b87e71d361fe406091c1023e05e452890630101099653681fb15920cec8a882cb1e8606ac3fa881515922c3c767909683f705e46538a5107122c7a0faca9f14da0d7c2ad8777066207d491881791592294412381fb163e29b42c58ac9048e2c3c7678c830e363e543f982a31d36099490c41fba4622b2454f8a6d06be04f419d9151161e3b3c165829f190507d658d86d90ab63d0c3f98e9b243107a60ad865f038b058c57c8a87038a07d455a846311722c6c0ba89cd03d229b20fac16315f207d42318a8683eb058c0ba81c502c6056c19f9155150e29b40fd913712b22b2458f8ba9048e1de40bc9225160a0b2c0fa8a5083f729b40e2816302b62a1c57c8b1b027a0cb412c836702f2294404b8c210fca1fac3df8e97118a20140fd8ac910e62ea41238b1f0ef2162c44f8715060202ec784879a83f70cfc8aa877d065a261458f889f00ae065405d82a903c207ea0e2c1c5150d118e2318b1c838b08bc54f416395f2056c56d8163038a1a0456484650cbe2e2c0f38b1d163e26f4536814106e6161c2aa8ab50f47196c1a08cff0936006a2aac9bd14da0cac166894c88cb1a0456481c502c62b6c57c815b150e11945ec8b1f0aaa2ad43d18b1d17d620d23d1c7790f2a21ec5288b05027630843f78587133e125c5874555848e2f6458f8779064e0d440b78a51027630843f288c510320784360922b161d119654386811592058c56d8af914da1e8c58f8749163a119455a87950aaa29423a4c327254911963408ac9048e2b6c1668a8714da1e8c58f8779027a0d440e2816315f2056c3a4846514a11d26536855598421f9474b8ecf238111962328c2f21d6189434986d1160a1aec44d87490aaa11a46508aea8f4704f43408ac9038a058c56d8af902b61a541ba895921ca1e8c5878b1d0a6e14b42bb870f19061ddc2ad842b12161fcc55a87e71d3620346108c3d092e29443688b05021e2f9444d876124f11a060e2816315b6056c85f8b1f0d020504461865f0b562c7455a832b0b0e0b644a6d1a70cee006a461c23b150d1a060ad8163038a42fc58f836d15b629b4340865f03ce2c7418f832b156a482445fc823112b0b644c64681950e08ec56d421984320a6a0e2ca9f046a2b6a0b1c15b15f22b6c0b181c5112a2c742ad832b0d02006c67b8677163e161c82c91a68d032b6c58e8a6d06aa1a046578180912b197c0e2cadb150e071458e8beb2186294446187c102de29b482c8bc2838b2b6c5438163038a2f6458f8357163605bc5288b0f184245ac84441c5963629b40e281e9959222fc58741c594da058c0c08adb150e0c9c4c28b1f038a2ad4023905912d1071656d8b1b13122c3a0b1cadb153e0d4c0e28163150e225458e855b0d0205bc0f48a51163e241e96990148d032c6c56d8ac91f2e1a044b386d9156907a658d8adb065605bc528890f156a169c1a0824b03d2066c4128b0506fa42bc1659122912b058c32f8a86906b05bc52841c595b62a7c1a98b1b14da058c543865f163a156c4ad81c515691a0658d8adb06562b247cb85fd249e209458291d5183a29420e2c18116362b6c0568ca5160a4164927416395b608c454f415b82b6058c57c8835038a48945828681153e0d9c0bc8175245203ac5288a6d15922ad491c8b0e8d0305d458c874514d90abe64186811a05071641a817502c6056c41a8af914da22545288b1b16321d1454f8367038a2a1c1578b1f1d2a430405d91cb1ee50abe58782af159222fe4aa88e1156a21ec58242af91d2079c19f877d1082033c0a480db055e2f145a78cce912b05e441a484f81e6225241ac163117e2b6a0b1c17f02c510f63a28aa282c7058c21e92cf15b9204e1198a7c8abb05dc51e443d84822b5453e817b148e07162ae8c21012e1fac427843c82c7058c0e289cb15b91d0e0bb8a708e1b05dc53a448d80aa2a5222fc7151025058e0ad83490aca015c3c786d102f6079c0e28add14a6058c3ab8e9f156e2c1c16c826d177e09144db416386922534592817714de162c56e817b14a60ca41b1805703ce1df4590848d05be25a441a91a702c6137c4118e2f1d2e117c0af41c5838a090456a47059ca239c41f78d6289db08e4551448d85e2330417743998e121b5a0e2c17b038908960f3836d137507160ad8225038a06b2102ca4715ae040455541c58aca455c3a183491d3e1d5c329878f0bd2079c8ac848d038a17a428b862f073e1c145dd80dd0c2a089a0e2c1e70e860d2474f878f0da2071406e80e11082081c2768f2f18d20e641028ad715620b3456241c586921d0c3c789070ec6071438649078e1a0edc30381c48e1b0904569448d869215943c786d10b5a123407280df108213b40dc86d78c1a3e2c11344ed95822b4c5738a49120e2ab2112c15b17460892237c2df16510e7e214860708410a1654a82df1545094643f870d05ba2b7a112c28502c606b611b81ac82c70d242b280570efa079c1b68ea310820aec44a891d04a206c40b182250e5e1b5a142c177050a13b2150c00b01ad0a161a481e7050a27f417582a1183212342378e3685430bac4fe8e29054208161cf80e1040a34da150c2eb13fa16b424680e51c76353451281cb155a2bcc5698aef15821c54150428583ce0d242b2878f0bd221ec8ac82ef050a34cc07082051a6234de9668d4c9a670e7c698c241157e) (ReplayFast.packedGroup 6 0xdd4498852d21c21e9434b89508293079c1ba83491082036c0678149169e222448e85d3036227fa2ddc67d0cf216ea31fc2db248d10b63f88c8283cb10b433d81e50c7d13fe2a58ffe8313125c27f86dc830f061c0c4881889ef160c38984f71dbe419a38ac36318a11b8e33f89868dc31b6419889e08b0328f40928a448abb1c6c566455b866e0cd451f44ad86620cdc521449186ae3094844446b8e2a2b1a22fc45f18022b7222fc23910250c7e1a287dc85ef1604215846b1719094e8ee8a4482b72a4c38d8a9c8033291438d8a4e800300640bf800080772a2c3898a84803f2c9c3898b14803300040ad80190076007c56a865f15c2156c48f8ae3092205dc0bd8a63148e0bdc1298abf063e19dc3278ad8863f2afc531889b15a611ac2568ad884a7197c570891f15c6156c0bb8a6302f6291c17b84910cb60d8c2c5813d0eee0c7c555842b08be19dc347849b0932094c8f18ad723b604043f28f95118a20743cd84ef15b1117e18f8aab06da3be451380bb0e46094c0af91e30fe6481456b42f795be0bdc55f92d321390bde0f3836d192a2aac1a0805705ed007e48f801f1602197c57f817702f6299c525855f0ab90ed616c8a42803f117c0bb817b003e156c1da855d147a265c3708a5f063e0b4c53046e185b2265a2aec17b0922157437086e323aa23243f990d9128a227c33b86bb00be076c22d8d648e1b0b4c16c8aa88dc70b4c52246e18b160cac4cb87c7148a0494527455d9fbe22dc91043b5803e117c248817b02ee247c1da8ad105a6157453a43b594b20cac2ad865b063e2af41da868f0936126412991e3161a476c36f9130876b2af452c865b1136289c579872304a611ac8f18b0d18ae045c1da8cf08abb0d540bd860114b1007e22f849102ee247c32f8b2b14e6007c567855d0cee2c54327cd03190515765678a7311362bc42358b15095b0e640998125077e373200fc65f02f6295c194817714e6247c595831f095a3f7c00f445f923e197c0bb817b08be1b843278a710aba28f2327c65f123e05dc0bd845f0dc2162c386864f0aba2b3416986e28e1b3f7c4118bc300ae21fc1a082f68dc329d452c91d5104a11bc5e1445f96562c9c5398a5708be0d5c1948fdf104631d2327ca55070e2912231d1d50dc1117e5958b2714ae117c567403b8002056c00c803b02f6292c32f8aff153207d468f403b8002056c00c803b1a4a118c246c48d15c5150619b882e88c7349432f8ae102f6291c19b8a950a82118c3a14541952a2b7c32f8ae102f6291c19b855b08563d0c06287f31d36125455f854115a611ac6368ad88a8316340b2906515ad12562a08bfc850b0b4c566403b8002056c00c8285092a05ec32f803b046a2a945208a9305a6265a01dc17b0922197c11a8aa51482265c16582d91522092c7e583410c9e126401d91e30e1900ee1258fcb0c9e126451384b30d660b147ea8d410ee600ec28b82c68e1b092c3f544ad85b22aea24ac285092a1c3432d85c3046a297224ac28502f61fdc3f787e9027a118c32d864f095a20142998a9312be40f42c486b3061a478c40686e91e322a7424a8c830ff626aa406c2e923d234b2402c4630fd20cac3a1c65b0c9e12b4299874320791fde38587ef846a2a9a3f5c6e91e32428c8e192928fd3197c3f44743861a156c3bb813d085616247a187f31d3620343c584950da21b3a2aec2df132d135e02a8a40850b0a143a1865f050a349c0bd855d09ae0d4c16f8600850b197c0bd87e90fd608d414283550c011fae11a8a408fd308d455247c98a962ff20fac9951e850066000815b003207d23abc6ed0891006600c8ad50dfb08ec540458785e6292a00cc01914fa161c5708beb1a31161e48f8ae302ee298c2c5813d0ef212442c3817b148e308456c87e50fde3a5c6418abf0dfa3e3456b45878aca05dc531891f15c6124456f817b148e30843f287e91d2e2314431889f01761a045558ad90b160d8c389895512421e6c55f8ad70cee0db411382290c9606c42c3401982ee247c11d8a8f14b605ec51f8019151a1d5c5458a8d09222a143e485130fd615842d78537197d1fae5428a7f077e11ac731839987320f223e4c17714b6247c547911f14f62a0c9008a7905c61efe8ef82f28eaf0d5c16f8bc3104623148448a84803308ec0bd8a3f02ee296c24887bf0eae29e454287c91506144c37e8019136a29ea3e4c91f151e05dc52d858b027a1de424b91db0fde267a3dfc56502ee296c48f8a8f09222a2c54287131312225c53c80bb0d011bf6289836f12dd1a061a2878f0dfa1bb424d84490d7618241134587860e1a122aad20714e1119e4a98a8288c71a443e441f5800205dc000817b08c607140fa838888cb08c453c41f5846a07d2231cad5150208c454c4389952a0a8e11d8a7684cb08c451f41fb84622a2a0faca7d148e07a661087e10fc90716531816394b608c452e4121951608c455140c1950a08c454e40958e561cb4224400182b6058c0e280010cbe2c740bc817514a229b415c91dd163d00060b18175153e29b41af8af903d22c742ad8163038a0cec48d81f5156a07ec56480c116360b9c0bc825701d6294458f830d066e162c2158f430d16031462187f30fee1f6c3f38e9b0f7a11ac0a7814d191e119c04a809102420002060ca6d156a07ec564891b04ca2c7c84e87151192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25bc3ca8aa5136e22c454a8795154a26dc52e859504862a4c5d48ca5189e2a7454c80ad1906326453b49b794ba15fc499899d90aa220a458caa7153a2ea488f8c13152513ae00488b1154605e4520855309d62a9c38a86ff153913ae00488b114ba05e45208553194e13ac5498a9908da2a74463c12517e900c601892b68e5f154c61344eb954613ac5208553001229742bf88b10672167444188c71526092c1708c07154a19a443d8cf30e5d231e2a9800914ba15fc2ce88811d2e320c54e472f8e5e231a458c00912de2a544ce8a9d14ba2a8c54c857911620d542a7859d24b21bfc4418125154e3a6c54980951465267654a896f091226b452e8aa5133a15fc6278a41136e13e43a58b74936f2f7449949ad8cba25ba4ceca5d15462a9454d857f06561af24b7ca9504822a824a9c6ef080922c62758aa283d71b4470c4009801207ac0ba8a9490fb22c43a945b9866a16e20f5c17503d6002455548478aa21bfa2ccc75d23c614620f5c599001207aa2baca3f0466294a0f5c175108e21f41a0816f148e15d40f5487d908e05d40b78a4708be15d656c8adf0aa615d43da8ae0908f05d44238cf9046e2b72423c175045e29f2403c62d1ea51eb67208a808c87333457d41eb86ee05047a4903f100e182c0f586428eb32b8456b8a7d10fa2b7a3a0c50315bd1bfe28189528b3300242cc817502de291a2dcc57d0d79169e27d8a4c8b33154c00485950af6169c2dc817515c640544678851137e2b5443d846d02d61662270c42b09c116e62bd817515c64054467885110f649142ce44e1a216138423045a78012154c0ba8ae115c60cdc79c90148b232b348318ac48a8b15148ba441b98062afa13ac17515c507c627d8b0c833713e4280874b15e5022627c8846801302240048a90811300240ad8009011200240cd8aaf0462311c53c88830cbe3a6c8418aba833708c43308a7882b708e455b408982de290a004c235001209d4044814709d62a7454c8bdb1102220c442888d118a1f9c3dd87c100462fdc745804f154e0d0407c8a930496169c0cd8aa520060a3c32f82cb0da2435c550408982de29040ad841b09d62be4441888d0fce1f04745804f01f207c4334856f0aea0d142c8877f02822a4c3a08ff101123484095912083e30d141bb81410dfe19a43288a9304963fc414781f1001a166a275c5031539106e0ad85b90e76106c92a8af911063a6c552899d1535106e0ad8bbf15f2106c48e903e883722343e0804f1525056e4b78a9c801308d40048aa302b609d60b78a4082b70ca454c8a9d0af2056c553837704ea2a840948e4114ee1d6455242758aea2a945f589b714ed056e54e85790652154c1ab8275154211e40948e4113ca29dc55284eb02b509d654e8553028e09d45d48bdb00e6220c0ad87e717ee0d0432f87e3154909d637c827510f62a9213acbeb05fa29dc462827518062a4a004c16f046a290411a8b8d17462a8c0048ba90f5a2be444687c1135a106c33dcaa51542311453b40098b22002439382e30cf500260048bbf15f222343e089ad952626b45524bbf978a120c5df8a9c97472e344d08aa2971b2e8c2a98b8d1d1e2a825d1caa3091226fc5f78ba917452fbe4df8bc517472e8c74d8a32978b13e45528a9d0e962efe2808a969777128408480f51f712ea654d84fb15392e8e2a9888317d92e3644088c517dd2be62a98bec94671a7c5524a2f8a06293a513cc211509289611c8b108b7340fc2dc8f488ef71cec27c85030ef6495450cc74b1629215674d869e8f6b2f7495947ad868a0ddc3ac8f490f5a21522bac86f0f69134e2ba84d293c32c8411f8a8a937b08fc51f49bb89061d2a4dbc16f19f219845fd8afd164e29542bd846d13a126d609584a08007044400149a18cb2170a064c0c901ce441c0b6499f85a62b2a295c231150214ac547496f8a062f6c44088c500462a9a4b3c5510875254e3898b4a92a3165443d851b24aa39d2436c9d914aa10ec52b471b8e36300c43689a0929b1c6c4f249419806231417e42838da20a0a498c23f151d24861938a8c83ef04f41ad877719061fcc3f3880b03ee262a48ec72d0e5610120b0c35f02c1242e34a89810d7633bc8da84890ce5232e12381ab190604948d248c38a2a3d1c21791af0f39097e46488c504bd20c6431883090e70c147ee486390c628cc382486387ce0fcc1fa8d54906b358c93183e11ab120c69568d608bdf3aa42f742a1801a0a82417c07b00f20092409c4c11c8520366e381cd1bad19f60c080ad0ae62374617453d8c160e3a29ac5350a7a19f440441138016044a329d03f0ca62542375c0010cd21baa3dac095068a3d2434887b4900b046c30982268fef260446a8a188fdf032c88447eb8d2a046c4c086050c2632c2325c36d1d3e192c32b892b060e12648f188ec8723192c0fe83908dd71bac32e80008dd71bac58c47e98a2a1e723eec2e704960cfc67346eb847a2a1a27ac52509e9134641886510cc61bac2e984d081131ec432880888a0b1414465474190021d023d4c72f207d1e6e328854a8e870dd433187430bbe0c1451786e51e591d0e2e2869912811cbe32886630a9519f639787a489ff3ecc16440438bda010a1e1c315049e23b208dc64b13024394296811a8723192c1c8865709fe112204ac3c3012a04da33dc3711e3e408463787a88cf3) (ReplayFast.packedGroup 6 0x111e073804108a10abe30989f6854b11d45924051890614846d48d7d00fe01420dcc45b08b23a043068e6880a336a42fa820901ca120c22386d71ad206e473480510fae450212bc1ed1d4907a663b8a8c837f4954292854f177a28e456141ab96422b2c4708b06806b0a9419c81e90af200240d582e704ae00d462f89cd02f203ac5d4830d037e21942ce8b3309f2140437c87750c62284453241bf9102220c74b81bf190634546038a44817b17042de8738806b002405681e9054a06ac12b83390fba0abc0bc8ba9006a20e45df818d0179165e580819b14b100d65d483390b2e1ad401a80bd964a25bc5294035867202f401a85dd0fc6169a05ec93514b207c405e46b596462cac6a585dc8b2f15e45378a7314ea28f453486b521490abe2bc81791752253c41c8d150b2e0abc27c8501066e28444dd8b8705fa390474b8b3199062b2a508caf3223e2b0241ccba914de29cc53a8a3d145620e42ee8a6708d211ec27c874b14c91f764df8795244a2d4c4a792310fb9253e599886509f622042cb88c514de429453a487994de211e5988a5a83570a944e681aa81132ea404445918b3a4acc6f38c2315f9084e6308afa837f29cc6038a3c83570a940f480ad001206ac0df821306be34542a881790b22129c5fb911f024a253c594421394e229845398a7506b2211a0dfc7330266165443d851b24aa2ccc6ea8e8510ca13c44408e69118a06fc70e8a1104262b4443c8acc96672d5c5344b2f959a447c594459786be15e42ce9259110204944628acb214a2b420d5c1e9054a02b41b5859702f2439c5998009026602b4597835f0b22129c5fb81250356371a597ca71165e29cc3da8a3c9667165443d865f0a36495470e822f1a51165e15281e9015a0024599859713b22e5c1af8bb5094e05e45fb812524b22fd423a8de6976b05e42c84b978af229bc5398a671c820cdc66e4597854a07a4056800902f22fbc1af8591094e2fdc64181251d2e22045da80890a4a15442cb8b97164d2fde47a8acd159e291428185511125164692a8b8d16aa49644418581024a3a6c2c88ace97df08dc5374b3386d604cc19c859510f614d428d92551baa2fbc59989930cca1cc487387fd00412fbe43d925502f204cc2ca851b1baa16045ed88811d2e2fbc5378a7114c2299c38b84791d0a25444c980e51f86104a5f7c6691e8629bc5e8c23314b502265da84690af24acc2ce8b27011229525dac57920f2167c2a88b26971b21942bc92550b3a154458549fba44229ca152c2a5046a02b238cc9fb1265186e60e8180854b02b40048a6306be23f430d81e90af216544378ae10aa22e345da84f909f614040b58ad30c620a94571911f157e1c64609870f148e1e5c7c08897066e45ac44542a58c621be45318243157e1f84680876b024a1fd4165870f102a0a925dac35f10de2ed45704b8d86be21bc57085510e82261a437cb8d0cbe13244378bc1957e447c5714b8d95be2e3443d8ad6971b153447086ff157e025457148558686286a30dc85503d202b400485950c3606023f0ca6319062afa30dcc1d0c360d7c3f08b070a9a13ec4c347e1983a186c11c859515ba05ac3f04b89960e08fc54140d98b2a2b7453e8ae10f9611e42a880d915aa2304627885102d61672157ca5914a60abc5224b879586447c5804b818a9a13ec5184b57958a447c5864b33824a29ec1198aca946349640928acb157e08fc53d485588be02b20f4c009015a21545ab81e902f2197c40d8a6b0cc228c457b41e9815a002442a8b57170229ac0f4833916662e1c5c68b8905ce03ac1868b15173f301c5cf4b8d95ee2e0e5c18a84971328645e04b879702293a599c81b06d603ac5998b8d2486286457b8b8397d62c52599c22f16652e060bc885483d3197457b8a6b150a05e40f48a4e96af02b4004885516ae2c445c08a6b02f2206c0c64b8194d62e043a28b10970319a457b496592ca2c425abc009015a21545358b570aa62e041198b109433165427c89712482120c50c4b81831a2e0a5abc17916ae08cc5994b3997122ce45c08b86978b43e46104b8197a22e025e0c35f177e2ed62a88986976311d45914b959a821f1478891be970b1aec5bac625080916e652d8a7314d216e453a4b31988a29ca42ac0ad00122cc442a4b5d96ba2d6a598ca6b133b153c518485590aa2bda449c3370afe449492c859d1dc6222a42ac99d015a2dd44498ad916623d0c42a87f2966326fc3308b9491272dd44ce80ad112619745984b5d96b210ec5ae4b319662206c5c2832b18f92e16118866117092cc61af8595189e25c44c385510a9a2f02449cb75133a02b44498b430aa619745da833718f9224e1af8c4f176249142a689868a0f141c4498b30977f01545954ba98aa2154c52b4ba38aa215345854b8d86be261a5bac99d001202b4531866118352cbe2a88553165d2be63348c1a933b2c444ce80ac9037154440d4a91a3aa294a519cc4f030126de5178b58817b154c1af857f24b244942ce8059017a220c74d88770715267611c8ad8930f031489247e18fc2220423a85a08c37305453143c18c360f024b7c7e3006922c63568986824f26744324097812e049a445c05911160532275c57f1d2e23140af845b21b102b654880ad09d6002452e8257154e2a7488f89cd152502b600485950302002452e8a9509d6)) (q (ReplayFast.packedGroup 6 0x35a420984550306076c1598e3a80e721ec4ec8259006a165427c851f0b3a3b8c03940c786e605040f387a280e7123c43d8b79029e053404680f901ce107420b882f037607b4339808b0e0214fc29884dc805329644368a46800b096401a80d100a200445ec816f02ea000c15782930af20dcc0ab81410412165428d9255169a36a4688859d1d46220444188671d3615740b680c71baa14b43878059000a1f0c01486810eb201cc03bc23b151d00a624780e301ca0e646be8d691cd200a41df80768abb03446d4811d08aa039473a846d08b21b5457a44559ad2104c0ed82b11c750abe2bc873300e206e443d89d9055e3a14281874114aa2bf45948b2713460bf2157c7330b2a13e428f859d091e223473e87c108da0aba0dcc5950a36495474240719ee21574594400382ea05bc12c803501a2004402883730cc219742448071037215a45d4808911063a6c22a800302da14dc93582bf0a061d045938b350f190afe12585a7057e0acc5e742bf857e3eec0fc445584b200d403881b90022165422a45a79baa3a144fc84f11f7639a2001c9b501a204b40538257000617da22ac51f0ad20e9c263849f0dde137493685c1136a1224330817501a20dcc788845502da14e47a380e1014e06bc03a840b0f99115677f8fb10b4d06e6008865d04b200d4330817502de2f64028857924aa2d542ce8881110622144628e9b0f761d640dc870f252e2ca4595846f217a2c320dcd2550b2a146c742823b00762ce2038c0110912197412c803502de03445ec80510b2a1ccc038926d098e490428f839903f101c639985790b2a146c92a8b551b52342c6878e751d0a167444081f90372115477a881d00e213bc6ea40c793f23eec063473599d235a2263c48118a61012249c03f2071101e66a8afc879f292c6c98afe873734148ca42af94962bf4561804f15a907263498cbc8307165420340c78b2a146c92a83ce8133211456a407f9bce08fc921401182de004202dcfbb0fba089a008c259006a034402d87b1207e05d47d88259006a3d2434b89230d321dfc48683731dfe088c18381ed00fe471c00880c7030501fe03f8a0719f901fe67784c70e69016e12c803501a205d4028857904b200d41b9814100b601fc04f81e70682006c1118cff1d8e12ca03fc259006a0dcc03f87e300b605d40b4809903920abc183839a880f490428f83cf9baa39a42788e84855f0dcc0b4816d0a5a14dc3f181410b2a0abc1258f630cda44541d886d70a3d0abe17782af062a0e6e7688228855f1f3c8bd41c98b2a146c92a81f8813f2764479859f11061f9c15786430ab6027a03fc05b02ea01442bc81c900fe0c8c1a082af93b223cc2cf88830fce3a6c321809f21a63114540409f93b22cac2658ae080ff05d412c803500fe092c096812b055e027c46f42af8392016c338418393b205d40288259006a165428d9255171a3444441890d0fce3a6c32182410eb101fe12c803506e60bbc079807f0306079c8cb4183934e468c7f18543030604d203fc37301e605042ca851b24aa01fc6888ea08393016c12c803506e605a404c81c9060e088c114806f0c1e4654792812b014e095c07385f724e600f43e7828c8393096401a817500b6031c0b4809906e605043f181c9049604b40958f63014e1f3c8d0873901ce101c14740998b2a120c28f80988393096401a817500b6031c0b482ef134e335c7f18025220e060e03781c8818f05a41b981410b2a146c92a807f1a220264125812d0256330405381ed01ce17dc939803d0f9e0a3a02dc05104b200d42ca887b0a3649546d4818300b501fe17783ce80b721ec92a85950a36055c10487e311e639a44a8805b01c603942498d7d1ad20f4403f802900ee1f4c063418390f60d143be83730ade1e3c32887e30dda0e6c734894f12a605b46ea84f11d0a060c15749538282460a4a7c43f03f107fe1a281ff1441248e18a824b19f50f3e4d391c701e70c54079405182ea096401a8051079e2bdc5ec8ad9162e11b42a7928b0cee006c41cc23b15090f3e12c803500a203442ca816f0cc2122432e881b17b215ec1e78a1916f2167444187e7029a053c07c808d01ce20e46d48e7503f2019c3eb48398912146c28f84171972254c70c43cf90362d745a1405182de01441e7881b15b22c4c58a843b162d1f8e06883731f7627dc3eec2231d923b1c306831a8faf06e477a409981a20dcc0ab820909060e6413e809882d303441b9814103ce0d0400d80b119fe05a23eacfbb1fd627da3e7c27d235d1ce61d382571e8e10bc43a91af0cda38642de85e1022204244f985f7220d1b5e241853908a2038413e84230bc219b235ac1e7068244f21e7c05102de096401a8611079e17d657b8b83149d0f3e0288259006a05bc30880d10f6240fc1e78f490d2e055c10485f5013207e46f39243143231145ad41f99b5239a422c8e74813310d424192411b5239a402d80e301ca35f46b4807f0052031c3ea87cf013207e48d08e008beb096401a85951e92146c2fa87010dde174a2fac259006a0144308903f1e921a5c34c80d10f620dcc43a91a10e6a0ad415e85a79e56088a028c16f04b200d4068805115ee248c56c8b1108f208fc5428841003618445638677145a2c5a028c34504b200d406881570b2a15bc43d878f12e2146c3288da9073606e473a80e300a1) (q (ReplayFast.packedGroup 6 0x2bd45268beb15050b9e44088c5180a11b458041db8b3e22044628c0502e705cc547403d84b200d41b98003030605143608693007a03441118eff0ed900568ca90cf029a005449f41c7868a33fc224414582de001c12c80350006060c06381c713b215ec45c8bd90bea076c17182e70b3a2204462814500a10b9e2ca816b09f608ec541428783de19ca0a6c59f110223140a6805083b7001c0c18259006a07bc00180c7038e076c14342bf93b215ec0018259006a0dcc15f877109f216744408883118a1f9c02883cf08da05320edc259006a031c00186f70ce5071e183831501a20dcc3ca86f30992464432b81da8307096401a818306e6079c068801b0c22068e8e582228307096401a81a30d8203441b982230c1e060c79287b104fa1a6a0c1c259006a068c0b780070d8203441b9818311e615ec0a08175038e27642cf88830fce3a6c04f86430efe248c190832305ce390418cca8d04762b82173ca8115fe21dc52541c78d8203441b981410efa0d146438321232a0934491800b02de045476389c28307000c12c80350dee1bcc37485d30305068e12c8035000e034400181a3038e0b8c173816f0f62269c7a5831885cf000c0e380070346096401a816f05c60b9c2de8ec713ee06f400591c90633435492942e783de19ba0edc52d03b605b20e3c007050e068e12c803500061bdc37986e90636060c392903e830705d42bd816f013d05ce5808901165505a67f7876c829b15e42cf8881118a051611d8028811f39d46e984e71cc501ce7dd8d40807b1bdc374831b09361b02003c16f000e122412c803501a21984001837300e6023c01e82e305ce433c18a83070b4e01f48e49273051d00f601e807d239249c48ae403d807e00f414681730cb21ba4476408f80e6000c00389bf02de122412c803501a2198445c8bd906e6165403d8079028a0b2c17182e7219e0e6c18a830702d2060c1138fc91f7649cc14780f91e96023c0b58d4b029a319c1ab81f0811f0c64047418384b200d41738169060e0c541658631117216543498feb043a201c0d18201051e03e47a5880d03f205ac0e384e7029905a63b08255098d051612c80350006001c039863101a219841b98277050e433c272876c80e7001c2448259006a034433080030b2a039c05580730a320e640a28f83077a060c574414584b200d400180070912051406880e7015601cc2ca866117b214640b4453187be3992173c6f70dd21d9424d86ba828b096401a80070cc2051414386c10d66096401a8007028a165400180730a321dd20a2c259006a001c24480030dee1ba424d8b8480e7122406880e7015618c413b814500e6113c214407385c618c43b084c704aa3c64227853700e6108a0a2c0d104ee18c424480e70cc20dcc14382231f760512143c31504f70c1c8bd42778dd2131a0c1c0110e6905a617182ff04fe068c05e876a80e746041434007830640fc12c803501a21ec41b980031e1e3d242e990b5134e05bc7a5816902ea178437b80071246465c183828f187609dc50a80728307000c2ca8259006a05040c1817509560b8c2d5827b0a620b9c28c86370dee1eba173c0d105c605042d5848305ce18a420e92c5040118a606880e70e6a02ac050875d0bee2dea298c59502d614c426fc24116210b9e68b904501cd09ee00189bf04b200d40a081830b5616541b984ab04960b8c8d88ef501a209ec17385190f9e1eba173c48304ee080417f427b83a230ca13bc483187649cc21142098ec60a320c1c16f0412000c0c1876904f6096401a82e702d20b2c4df84df04ee03442f1805f16aa1654073808d0e6a05ac2988a4f11d6458a2f1c0d106e627dc111860303de1a6a13bc373028209bc13b85e71ec619b226fc0d10906413c3608227062a0c1c3048f27037a4724147418384f6096401a8003041205a426f876b017a3fbc06886c1044e0c541838f61001647240c144df84b200d42ca800302d203444df83730a32120c2f184df0c52433c86381ef0b7a19b2314c42318760bfe17f8ba68bc705a4068837313ee088c0f78ec70cd9169e01f925c8abb2da489c427b84b200d4001820902d226fc1b9814104f609cc7b191ae8a6316540b5845589f62e2212bc0a704ad08260b78208857f02f478a8315049e40a4114422d844e088c301831a8413096401a8169000626fc12c803506e6034411682bf11de082420dc315060e104a15fc259006a03441b98003045a0afc0b6852d137e16543ba876d0a3202f422a84df0c261b5c0de8c3b23920a3215fc2bf134e3d2c20d44f1862a0c1c8e142bf8eda02f44d382be88ab096401a8223062a0c1c5ca422d84b200d41b980d1000626fc12c87cf006908261168209037a002c8e4841b9f060a32209c5e31e290afe7a589c280e7165428c807315a629fc11f8aec855f281456042098c52413c304822c83b7269c7a5818383460a3a047cdd1011e397c73984f11509053658b8a4f0aa620ea039d2810a022122028ca7b18062a3a014c41b15c5004627d850115cd001639980710371000e12c803500222f64028816f02ea000c002887b0052031c039850324862bf45f58b2680e701442bc801104b200d40688175000600145ec816f055e26d443d8029018e01cc1b9814d030605b415f85370a5a49aa0c1c0d1025a39d46d487d703f1053624780e50732) (ReplayFast.packedGroup 6 0x134084887b24aa05140e381bf0355071e53181b999be29ba0d5ca31029b0d541ad8abe807b00f45884109939a000c02681330b2a21ec92a851b1baa05e40b48bed11061f9c321805b00ea049411e8a7a819305a45b5859d1102220c74b88c50fce016c03a8071170e320c6048b4080eb2bdc5138a4e80b7299c51e8c2114b5013602692410b2a013431d851f1cfe077c6b480dd01ca49cc0ea8200809b096401a859500060134627818110d2022c1d3848302661284417805b09f20e7c7f9842880b701340018259006a1654627818110d20d9c19c83830266128443d808b105e0324055805b1a1a09bc39a405b84b200d402685950006313c0c08367011621a409984a1105e120c1d3805b0212108c7dd855c80b701340018259006a1654627818110d20d9c19c83830266128443d808b105e032405380db09060e9c02d80750846178418b414b8aa643e40a540c989063d1c073842f10ea19b42f080cf0b7a235a026c259006a022c0018595009a21a40c08343015e286c2ff81af019e165405085211736387431d81cd1cfd013692a85950006096401a808b009a06041a18a1b0bfe033c05782ef0b2a0284290863b1c76077473f40a189063392026c259006a16541b3851b24aa0284026863b1cfe03242de814c809b000c12c80350b2a04cc92a851b06ce120c02680c90b7a33bc1d492bd11de332a064c7fd019639fa026c36706720e0c2b7878f06fe198c3768273050209fc29b85d301ee0324053804c8143165492a851b0142120c072863b1ad2077c73f40a18e6606e492a85950a36000c12c803506ce0ce41c181791cea071c5aa9255014211d40d58916838f165428d92550ade1e3c331827f179e032c8a58e7e829b07340ef8e1d218e35a2065c1d503be38048218d68809b022c417848301ce033c0268024814311d40a6408b83da032c21880a10115068e2418f46833b033c1e140c9819e03220a6cb7116ca44045b7411186b62b42084c5e10ff9038e4dc8c168193416c11381b30635027e29c852d0156111a024c24b1982012c144401589561ba420240038006096401a80d10c22031c00d8373000f079c0d140038006038c1718007013e21ec02489d904b200d445c8bd90df20dcc068816f0bea15e400a814d03da11a406484a1050e042405c839b01ce01e42368c38821304440ce9252819307b40b780d105c621ec37c8373134e059c05c80c901ce042450a82870a2a0eb2071c259006a03440038003013e21ec02489d904b200d45ec86f906e605bc2fa85790392092c25589b52362071c5bd89cf02da3bd4387853904ae00940f687ef011619dc24d80e301c20b9c0ed862b251e167423682718a022b9212bcc6309e216ca0e3c1c90496096401a91b10006027c00389b509561be41b981c7004a07b43f782230d1e0af445541c798c613c41118229057a071a0e4c049013e001c001887b02de17d42bc89d904b200d445c8bd90df20dcc00a8315060e106c14580f9057d071e936849a8093027c12c8035000e15a400186f906e6050402482e301a21224224826f038e12840b6839b0a6e14ec0e4825709b2073c4e4827104f20c6c8f1875f0d76113c10e80e71372080212bc76124da10120e3c14106e61be417180d1089212241379197063a494c78d85430392039c0b381c7039e110c26141cf839e0e920e3c445097d012604f8259006a001c2b4800311722f6437c83730282034424483cf038e095c0b6853705fe27241d2926b074e3cac11486770936093c8f18cff064601242bd8471055e2b4c8d38af280930184024806b055d0bfe12c8035013e1654001800701a20dcc37c83cf038e095c250839b0392145432c90d5080a0f0c7958599219e0bfa12bc259006a001c00183730df203441e781c701e6095a0e7c49f080905a62a9854f1495027e0b48259006a000c0ba800702de05142bc80d106e6027c3d888f3039e0b8c8cb83071d3e27642cf88830fce190c13ec24103ff08f453e41cf82d2050412c803506e6000c00386f902de034404f87b1124619c43be834503fe0c8204fc16904b200d40018175000e05bc0a2857901a21be41b9809f068a15ac13e81cf0cde3c0c2f686c113ee3cac3b38f25237a44520c1d1d1110505a6001816903062ffc12c80350006001c06881830f6205a417186f9124a2eec8838373232e3d2410e855c84f70e9c241841e8307000c0b482e304b200d400380d106e6016c13d81830bc61da43048f930c6e05b429b89c88307096401a8003000e05a4171837301a2016c13d86f90892060c2738fd91da2089a273c1690006096401a800705c60dcc06886f90892050417f826f84de166a224c569076604444d391bd09b909ee28a83a70906107c210805f0bc505a612c80350006001c06886f906e60f3c0e381690f62248c12c803504af09ec8cb416986e61be406883cf038e21ec0b441c781a2092c4da91b104ae00920b4c1690d820c5418381c682d323bc0b443cf8ad20ecc0888c6309e2137424f88ec838f3c5420980bd1da9060e43d8006828b2c4456c803d847e2a12003c14104b200d41b98003030605143608693038e001c06882231f7619dc2bd80c711722f640b78b4d0bea00541de83cf05ce0b8c01e870f16f50b9e2bd82e703b50f3e2ca86310d6e146400881f8877b2d342ce88651a96)))) (q (q (ReplayFast.packedGroup 6 0x1f9c4408e97080e01d464180a3194e02543ac8b3706320d5435e810e81472b0c5228c2114f502062bd89c724aa165428d8a6714d629a424b842b1a16343c8024047802a271c0018259006a011c45c808114ea2b8c58b81f1161a0d540939259165604942648ad08103096401a80471172005400189c70b2a01440b5814b01021e546a580a306da092c1718fe9116e1a7a051c14b050e0b5404bca850e922b1a040c003002a271c02380510296096401a88b90b2a05ac5b5808106da092c17184c91fd217d444083bc8103052c14382d5149e2a1404b8ac680a3096401a88b9002a000c5b5859d1102220c4628e9b00a21e540ed836324b2302408e870f16f6042412b8a231a39014600a800316d6167444187e71102231412c803500ea016c88f836324b2302408e870f16f629141438c2100a1011e00a800316d601244e39255039202040d5859d111a1f040238a75151e0c9c237898c808f012400a8259006a000c92a81c9010206ac0268b6b138e0d5c05180c9008e423c5a59125103e4962064c2870a9e16745a5888100e223144bb8b12814729c453589b30dfd020692a8003039205e4026c01500062dac02481690192167444187e700ea016c4e681ab06aa101c37f8c1f16010056024808104b200d402680a30092020421a80150df2313c17f80cf162e165c280848115e5033e02480810146005437c800304b200d445c8c4f05fe13e41918345019e092c173872323c5033e08480cf0a020afa1a2ca6b0a022992191c6f909020e9c3a581cf149e28f4255911f14890bfe27c89bf000629cc58a8d1d0a020b8c17f8af085cf12ac20240158146096401a81f1002a0284008884c83e307c458b40158092096401a80811172028c2ca816b0006052c4df8d4b065615ec5d184f905ce0db412582e3002a3fa43f28881116e1e2c11d8a830a0e0bfe31884e50ee10b9e0a582bf05ab13ec59942bf949e1cfc563414b94d213ec53540cf95821cfc52440a3810216540018259006a22e4519804904b200d4040804d04b200d40018081117215ec4df8ba30146033c0a58b0d15c6049c58b414b8b3a220c74d88811d2e096401a836316964704387811d16f61a7c08440a3810226fc5d18259006a000c45c857b0b3a22045398b2b057e028a067ca5b0be229d2051ca73151a2b845958acf064e280c5f84081810213e402480a310f6313c9208481019e2c9c3a58a54819f1dec51740a18116215405785ff019e0282051d255010316540518003010228ca087c55b0eee15fc2ce88830fce04f492c9125141a222c523810b847628fa040c04904b200d40408695021615fc051887b0ad20ce479d8ca722a214dc29c82cb1302196438782d50c321ae43028fd31e8e1d6c1d3808d09ba03e4087814b1752295443e859c85ab329c43d890a810316540518003010228ca157cba916562b8c49a8a5906aa224a040c10b014621ec08f811110f6129c12c8081164e249c2a8889302f2295208fc24b05c2047c8c58ba8823f0b841258259006a0ce42bf859d1102220c8ef8e9b16562a3c9558c070da21cdc52c408190f602040bc8ba8810321ec253825902f215fc2ce88830fce044492c912500b20abc880811f165624d40408a58855f23d456788931489042e051887b000629cc52d8551066a15ec2da40a382162e8c2bd859d11063a6c065875901462c245898127164d028e0858ba30092096401a8003039215ec2ce88831d360abc065875921ee02ec1aa888d0f821a5413782d510aa028c2ff81af044d0b565d18b37143d032e0018ba30092096401a81c90af616744418e9b055e220474b85950a360ce46539151059626043878cef01962c4c6418acc81972e8c2ce88850f76032c3a942af94e229cc52d917914d107265d181c916d60abc1b18b4b003e17c401d426f8afe09bc16a85fd17862482157cb2916562a3c6488b0c84df2b3c5628c9114f507262dc8a708357000c5318ad910de0d8c571410b8cba012206cc003030101361ba86951e1e12245c24049800601341378049055e072418980d915f629bc56e8a8918c22fac09388b714a62c1c74b8c1316610366001826f00920abc18981c90af2042c06c832b047e1eb2085c55b1c820262082ca67147a29bc0948a5a80930b9c13782ff0afe0abc62780d91712012408281271621041617f857f04de0b9c15780d90092313c1aa8b890a9a2154082810b009a096401a823f12222a142d18b81023a022c12582e3073a0092024c2e7055e313c17f857f04de03645c4854d10aa04140858343027e013458a8d4b009206aa189cb23151a08fc57040498006096401a836d04960b8c7b185d7009207b401281af073a0c4c7f684990bc2350218bcb33135e04461b1811085ff000c537826f0006211a173c0030b2a0abc0c042bf86da092c1c242af84b200d445c804c84df01343ca826e850f2e1c57b426f84b200d4001804d1fee0d14785421395ae1534613410997822b62026c003009a04244ec81c90af206fc4418e9b050e09bc06c8cc304250a1e0018595030209be084804d13b2000c0e481bf11063a6c0ed88811d2e320c12b825910d200d212bcac314f6430c56741db98e2299a0e4ca6b15ee2c445428915162906fe2bc85908213000c0268109037e16540c08259006a092c1b68345027e3d8c65141bf8006) (ReplayFast.packedGroup 6 0xd8c1af8b8e8837122434a89810e422e121e7c393188d090e1a8824287870d8c3bc8553027631ac2cf8a091102220c22e8ce10a810e763f287e7073a4a7a157c5530276167c441888d0fce1f0474582af25090ef6123917d19050ec61af8f43048e487a1d6c8b7074b0c641484005800a252c5d7439f86c231e21cece97118a13ca1cdc50105210e1623a88c686ff187c16e87550b761ac2091c0c3024643d21a1c35f018a11c450443238fca0c6674b88c50872470205bc32902fa02dc4114015859a0052065cc11060e032a17fc37105910bd6046890285cf173c7a442d58762174a15fd1cf17d10abe196877906ae22d45f4419d8e26067213fc2d10e2e1412137c46d0455095e2bc84e084870b3430041f19f8232320e4d1db0fce220c28485290db906ae60187ed02f9067623a867f0f25062e3a08ad88297140456c412788ea2b7208fc1250e35046e2a3854482131f9c74b8777027a057c0c3888a808f140c023405386aa0c9c2bf859d031e0424029888082130c9c2bf8cd10b3903661b186fe81971a5440292bc816f15fc2a98a030b3e0d5427540698976112a023c35b024a28e42929258802b04943e3400596922eba001c01504b200d40018595000a21a40c0836d03ce04fc5f04005802a096401a8003008e047c00286610d0e27645b58069183a02dc0a681091a3a319c195878d116e230474b88c510a2168c2ce8f01181207c205bca6b14c6052c08d40a194ce29ac5398a7514c2250451e409d962611ac58b4005823e011c00a8259006a000c002804913b223cc2bd859f1102220c74b809d0cd612a42e286971175027674d89d9031602744fd85a3190606742c04005823e011c00a8259006a079c001800501962dac33585c50c82344c1a78d07050e042468e832b18ce39044cf40058b2a001400a8259006a079c058806918fe15c405080b711ba14643d740698b2a011c06c4005823e005412c803503ce00141ba804911e615ec034866b0b8a1a5c6894005808e165400a8003024e186c00240cb82d206ac0e482870212032c0edc125223e2fd423c8b24839306ac0b48a6714de29d45318a6108f20d5c4a641ab96d629ac57b8ad9158e2c4458b8a4f198a308a08fc047023d01a60938047000605a42cf8881111a3a5c3e087e100d2320c0654127808e137c56c411f802a096401a81e70006165433e4047802a096401a834103ce000c45c836722da05e408f80470cb61a1c093873300e20014697926d0baa255c4764047802a096401a8179023e2ea40018047009223cc2bd859f1102220c74b8e9b03162e5c6418a45033b420c567418b962a47545274047802a096401a8179023e2ea445c8003008e04cc3998127172e06fc0388d1d110637748ea8580824f29ac58a8a4f23ba2c5a08fd16d06ce0d040f3877d09b5046e53a89c114c1032e1208aca813b1f84523899515c101a65388c4114c10136538871714c101263bf83751f520d04024805712c101261a081e70162022c35a8b4f033a0092023c34103ce0d9c8b680b100ae276a00ac049002a000c12c80350b2a011c026887b00d213e406588b921ca14dc5f2818080d300540248047009a21ec4ec8259006a15ec34a80030b3a02544408883111a092c6538e970fce3a6c3e081db013a033c5e189490b4643dc16586d1023a02ec608806924ea128479584f10315033e6188ad4813b21ec34a80c9027e0d0c04e8ff08197025c2bd92430a062bf41fd8b26812f032c58a405194e2140c535404d808e0054026887b00a2304c04b8b011a562caa04bc015008e013443d80511826000c04b82e30496096401a836d13b23fa43f288b70192156c3c640c995fe2a346108a56812f299c5398a5b17d628f2028c047009a21ec12c803511720054001805109f2025c28080c91a3a0a1c0848a11019e2a3c568842d2185033e024863108da4b0a064c1db14ea44a4530409794d62bdc58b8b15012e2b62028c015008e013443d89d900062dac028859d14ea020658b8cd915a1013600a8003008e096401a804d2486020406480cf0a0629c457e8b29164e2fac861811b14a9033e0648081008e00540018259006a29ac2fa8b17019e046e09388b68193013400180c90a062cbc53840c9802a02044ec800314d617d45898b17162a05e421d8108810321ec023404d802a000c5b58047094e096401a8081009a27642ce8881110623143f38e9b03b6047c06480cf0236049c58090c3151d049e4628e9706da48244a2821d0139046e59392b71655033e57b8b1521862a12064c4070bea4adc157404d8102011c4f6804c810300540018b6b008e21ec4ec859d1102220c74b8e9b03b6095c0888c8301922c5a023c049002a000c12c80350b2a271c023857b0102256412180951a96032c27d8af507f62a0a065c57b15ee0fec54240958af6167444088831d2e3a6c0ed82571906033a040c0150092011c2bd89c724aa16744418e9b0196020404a87590d3e043e11d8a8c819f2bdc58a82f51509020606580cf0006012400a804704b200d4040857b138e49542ce888d0f82220c74d88811d2e043c3ac825704de320c589410f86861a5408d85c70fed032e06783430092096401a804724aa165428d80cb22aa046c61789810c0a3efc13f8020819f000c0248015008e0964040857b138e49542ce88831d36)) (q (ReplayFast.packedGroup 6 0x220442988c508f2153c17d405183ca0dbc533800500a205e415c894b00b50146002817906de29d40018a5f14d6299c0028a3d00a229cc050893d17d61364538405186de28f40028a6b067e197c02d87e50fce23144418c0317b6298489b805083cb00140bc836f14ba29ac2bc8a670a9e000c52f88db000a28f429a8a6f145611e4611882114ea2204441888514e6214c0f287e70f76264c8ed920f12060b2c53480fb01fe0244912856b00a229c478986d108561a0c3a8875508c21c441e0453580060dbc52f8a3d065e299c2a78c4711061f9c74d805b0cbe1e3453944d9a462296a1b7c17500090d46588853515ed0016001800506de299c5358a6314be15e426c8a5d06a229bc4108c2314e622343e0817d14c203bc66f435186de136452e8a670a9e000c52f8a6314d600142a28a7506a229cc49e8a71171633b452d43518006297c19289590c9229c4530835108dd15161b784d914ba000c52f8a6314d600140d58a61195e149e11d8a5a89b30dbc11a8a6286df05bc002410b82162c5a011cad7088a2b82002c595030205a40018141000a008c1b980d106de2aac5218ab7155e2acc1948479047e15e453c8e4100362aec33b852925161ec455e436f81a20dcc1b78ad515b22b7452385791042308c0948ae1110229f442084d9118a03cc3d8802886df0dbc01e836f0a4e211457d45278af2149c61192ce8a4f220c3f382410c850dbe0688373028205a41b780070f6215ec27385290b3e220c74d85268a6b208458a45278482420c591400780360dcc068800686df006c33b80d106e605040b48a4b149e294c2bc882108f2295c94585290f622962011c00509b6008c1b7850b94fa2a541198adc86df008c2a38085004615e422f81fb95322a840948a768047008c0fd8add046e2a520fdc1690af6139c2cf88830fce02148ed836f03f612de5128a9c86df0bdc12bc25715310bde2cf83530472143459142579542208455241fb8ca607ec192850b17ad07ee54d856b0ba102165ea8a4080470214011817395aa2a545158adc82172a745888a2b15ed021629a8aa6804705a427380230a8a2c42011c239096e2a9a002c16900061654002810b1556290c5578ab302e629e45f58c2115761f943f38bd9118a220c55e9297004602145ed870f1572327c55841738006006c67b8677157a11b4945410b97b20dbc17b8a3b03f617d42bc81690216095c09d817308da2c0457f877906ae114c17991ff0a1a1e5c40e84e3126505ce0b9859f055e0d5c2868a8c85ef0dbc17b80d10a4d14ae5428a8f13122a2a293c52708da1bf2293c10b0af605a42cf8883111a1f9c3e0807523b605f4051852718420abc5804527951e2a0c4c4864b15150dbe00d8cf70cee197c51d825715aa291c57082bb97ba311a12bc16904ae0aec2368b01126e2bfa15dc57b0b3e4a2c4418fb51655095e0b48a5904ae4a2a002c4db057600140fd823517f22a620fdcad514fa291c5f58ae0800b0aec00281fb05ef338c56a41fb834e3d2433b8169064a09940fd85270a16165c32b85c283f70d4c2bd859f1102220c446823110a61f9c3e08a81150a0bdc8ed817d23f229fc54189eb06de07ea0d3ca991482319453b40058b3200142958c28800b15ec0b4859f11061f9c03a852b15aa00140d38a468b3315ec54a8a4114ee2a9c29282ae8577197c2cc82ba8b572b8449e8ade8b4f2a74552893d1545166651d81690b4e166429245a78af605a42cf888d0f82169c2bd81690b3e220c74d8235198d169e54a822b02fa42d454942bb8cbe0aea2ccc52719f2165c49e850b15c1165e2368afc857705a42bd83490b3e095c2928c4716022b545c882bb15fd0d2644088c5057e40545718a5906922caa15fc88d0f82220c51d8a9514822a9c15f8aa48b232a7454a8aa713122a8a2a3c965153915165508545164908ae2bd8525045515160b4857b09ce2bec0d38a528a83140c52a453597ce2b8a137c57b084a2a04546826f151514a60f38841109d149e2368af68a4b11b454c425788da292a115caa5154608ac54e41a78d16069c12b901489b700d40048a5e84af232446687bd04ad0d261a9850c857747fc80a420f84b6083a0c8c14906ea0d240f384db0f1e258415d8665032223544ff450d865e220c8fe888c8a170d4c2374509971e06345dc4507865e154c23745058afe0d5431f410982122092255c57d0aa612aa24ec45d018602fc40e87b709de1afc24e44f3a3f2223c86e420f86c21de4107444991f2312a12ec52709e508362a8877706aa15fc09e83252496167c1068883111a202c74d87c120da09744c640fd865615fc22480fc89e716243ed44f189f2218a275c6612199139e479800089c32e6c285442d86aa10b2054c0a90d69137e4e3800089b70c2429a41fd8b8a07f2112c143044913660a089de884b2764000403584b200d214fc359053d05460a881168233109408c44c9828625ca15dc7810575130e37080cc806311e401840cda0d2033213fc50d08f615e4855827e897f0cbc25f40318afe140c01844bf8a9a04040c1c57f03061672255d2091b1d12a62bf854f178912862bc857f16cd10e619681950871110e2be844288df15e4281892e88d71de409e8865092e2204215881c8893154445844478696194434244458da62192221c357031d10e61679210885b) (q (ReplayFast.packedGroup 6 0x9e028800501422ca406c8b01000a15fc03a8b25184622143dd8887113a220c3f3850308f2153c0018abd126a00c402881791082089452c8939241e240c091802701f602443db837e814301440828031000a014403a81bf11023f7c06c403180ea0144002810b0062489426f80cf050e2d5c05081db09f62b442ee8aca819f014403a810b245200c60188051000a033c082c17902d100c603a8005133a00c206cc179019502865538a93023e2a6a018c54f154e2a8c0188aa080eb014419f80750fd6014403a8179000a03640508003020a197c37d81a7133a056e5578ac3149648e457a41058cbe069c4ce8ac3008e2bf206cc05100ea05e40b480050afe48a41c892550b3a220474b865f1e86069a03ac051000a15fc0bc865f02d2036458b839d00e903660b4833f02ae032c89b9225050e0c5c5ab81250b0213ec2548a7a819705a406780cb16522954545810519a9033e58080d915f9032e28192b31102231495b8a5909522a3a04ccad10dfe2b3202dcad10e3a2a4a028c00300a2016c56a8aab000a15fc0658add10422b840ab8ad91846220474b87e101322a540a481fe8197000c02d8aab15b22b5402880050afe026454a869501962b8449e8adf1716226c53e8bab1201032e02d8099152a2b640288005130a256455f804715bd026602d8ad5133a001202dc003000a026421280cf155e2acc02d8aa9024a11b45fa405b80a2016c067800301322aec55780050afe0cac7208ab715660d5485f80cb0a0621fc61b40cf813200142bf815b064a109427380ce82b70c9404c842500b600141aa80510afe0834237801502b62bf485f8ac2841b2c544b18b131716025a0adc05100b60c9404c8425000a0d542bf846f002a032c5678acd17160fec53d40cb80a2016c34a8099000a15fc85f8b2701962a2c2cb890081970264212805100b60dd400283551df2165c507409980b600141aa80030afe02645578ab30a9e032c55b8479184608fc504888114f202ec74b884119062aa2065c09900b6000c02880050cbe032c1938a788133016c002800300a215fc19280cb02b62bdc57d80151586052404c415b800a0144001805b064a032c273854f000a0c942bf80cf8b3e22343e0889481970d542bf898512b227f406580bb248d016e067805b0006056c056405b819e016c002857f04ae267457f84e70419033e00280a100b610940028355000601442bf80cf15322abc57f832508de111400a8afd15ea2b0c3938f7f03fa1a3445582cb018a491a067c005019e267405640cf800a15fc192801500b601441158425064a0d5423780cf1efe1c9c0fe868d133a1094192835508de033c2bf8525154a167c222888d15361f0450e88aa84570a0c00240cf884a2c9c11585970419016e002805b01432a744ce8af680b7000c0288005019e016c05081fb956e079611f8a7881432f8c2bf8325002a0d542a7846f014207940428f771efe27aa0f2c57f133a07ea02dc0cf0006016c002815700a20c4c2bf832503ca005456143138b2a19240c041e5800a15fc1928015019e0d54028854f08de0792141c99d15250796090886b13d1033e0028003019e03be056899d155d033e32f8be3064a197c00283550a9e11bc7fc8573053203e405090eb09ce02dc1418c2e816f267454d40a189da2c82028c0050afe000c050805116022c5c5718abd0a9e0d54192801515a202dc5928479104208fc5048b2b19362a3a05bc077000a15fc58b8003157a0c9400a8ad11602197c6578b2b079e2962028c00500a22b542a780b7184e2b7205bc00300a22aac56c8005016e2b8419880cf00a202dc570800515b2447c55f8ad501423f7c65782fd148d02de028800506c62b542a78ad90dfe2b7c88f8abf0142197c65981e480a30284001800501de10940288aaf15ee0a1c1928323117d01460778003000a014405b8ab701fa2aea05bc05101de109405080050afe0c941a882fb016e0c4c07e8c6106de22da17dd11f1a2a03f456540b7864a00147ef88be80a303bc21280a10006001405b8ab31576447c1958aa900a20c8c5cc8a78816f03bc21280a105f62c5404b8005016e293c6578909158d02de00280b707820bf2191c31923be0b2c221405181de1094050800500a232bc68a8173875a4882077c005014205cc143832315f602640778169184d0c8e0b98003155e2bdc4c48afd000a0a1c0508157199105ce00280a10006153c1918173184e2ada0b9c0050afe0c940b98b11184608fc4408a03150a0f067ef8ac686df447c18c844300a6334a0b9c00509ce05ca191c65f10720bee002846d02e7153c1b187790afe04f419140a1800a05cc00280a10919033e1d680ce8143001417d80a1000a10b402a8425000a2a743bc857f027a1494191c59f13ca10ac440881d1d2e13bc2d140a1800a02840b9cb01133a2a9a050c0a102e62f8c00280550a9e00146138aa08143001424680050142015454e40a1800a028417dc0551531028602880050afe153c17d82310cbe028429590eb08d62a0a17dc54f00a200142bf80ad0b2243ac2358a9a83cb291c53e8c21020b0c8c25440a18006016e23280ac80a33fe4002c003000a0dbc5338a6b14be15e40f2805114de308c410888314e61f9c02d8a7502f228f408291db0cf229a42b5819080b70dbc5338a6b0af201445378c231106) (ReplayFast.packedGroup 6 0x101208fc0050cc2106c53b8a7b1506432c1a18539034629fa088c65d154a198460640cf80b602540678ae314c62b842a8833102170a44082c319231103be2468a62819f025402d80050cc2033c03b8551064a05cc00286610a4d033e0028661021d032e27c89bb0689032627c91b315e102de04a85ab00b602dc04a80030af2001419280c9015e032c2d383750d2a033c222893d161229c41aa80150122055411480bb10fe491a067c695000a032405783250af22c9c5398503008e0b6c28283550122063c05d8ba302aa3042065c00500b60254065893d0462198454540cb864a2c9c53980c50a09032600280c90196111449e8b0914e20e4c04440cb964e29cc1aa8506819328f452b896314a902de02d80b715be2b8c3a08a630e260d8c10588971696116442e40b7800a198411d805080c716540c0805b80b62f640314091959a24f45674063800a016c0b780b70cba28ec0318a4715c62b842228ad7052213e4280809080c7001432e8ba9091215e403180c916561114586819b0e31032609d80050cba15e43bc8357019613e428080c909f62b9c6a5863105e624dc8ff80ef258503262bc80050cba032c28083570ef204ec330800301920abc06782f3126e47fc077d29709c6114c40e40cf8cba03442448af110c213ac62a40cb85b2004a064c579000a2a34286859d134a13e44dd8a7e80c7001432e800314b20d5c1da837d00c6209205bc16f000a19742d5807580ea0014050835713122c9c28680890061028652c898914a9016e002805b1342001432e85a7046a16aa02dc16f0af2001404a8ba900b6291c570844515ae0d242ce89a509f202464dd8ad280b705bc02d8095012209945f98231151a025e345893680c73a6c03140958cba0012048c579000a29042a9865d057e2a94432859d134a2a6c27c89bb152d018e0318a5680b7198400240518a5629f2018c2590b2a19d492a851b13623a0a002c0050afe009c02d8af7162a00c4588800310422aca018c05b15ee00c40138051000a025c15c80a080b7014402d8c8900b6009c57f8095084a00142bf84e713a1016e04a8003004e0144002857f00b62aec55b8e4102f212b202dc095004e109402880050afe05e4273859f1106016c4108a9080b700142bf8027084a0254028809109ce167c4408e97190605e402d9231159d02460288179000a15fc04a80b7004e2c9c59184790a0610940df88850f76221c44e88830fce24b452b8903241e024409188e506fd02de41080a3927a2c8204ac0030062009c2128051000a055c05182b90d2a02dc5578aff127a2bf42e5889b04e2025205bc03100a2028c15c81790006009c0028c491d2e320c06480b714862aec5f58a78819300c4051869500a20ae40138425000a055c2e5889b012a140456040b784de33b452b8b270a0612a2051c003000a03bc0288179004e00140518a9915fe07d452540a3806201440138425000a028c2e5899d0a4a231c54940a3933a169a018c02700a200140188b1701462a740bc8b150bea477452740a380a200140188027162e05e42bf800315662c54198836312262bdc2fa8a4f019a0bf45898e97118a48c40af90d904322b1a02dca57151a04a459140318006009c2128051000a016c0188aaf157a0d8c88f86ff15522ae417291df189100c6028817900a2016c013800500622c0452c82bb165500c61b38031014602dc3f28c490b0e032205bc367084a055c9048319060e44dc04a40a3a23e48c41298d148063000c21280cb006201d40f383630dfe482459382fd14a9016e0018027084a014400280a3157a0d8c37f8ab902f2016a051c05102f2009c02880050146016c5808a5916560bf45f58e97151e320c9188ad080b701440018027084a001402d828715fe0d9489b82e5095a0c147f4918880b70144013800500b60d94918913705ca0c147f487e5116e032486182fd147d016e002911f00b5028e00184250b4e00c41af80750dfe2c9c52a84ad074a0bf203acb2b127a2ca2018c425155e2c0457f86e115f9009e02880050afe0cfc03a8179000600c474f802715ee2c445598a4f160616dc611402780620144013817902d201d419f80050afe02dc33c913709ce028c2cf40b780a20cfc0188e9f000605e400280cf016e056a051c88111063a5c3f38c83014503660018ab71596294c91c8b06816f02dc4ce80ad148248e454940cf806248a4028403180060144013817900ea00142bf803115ee2c445898ab3149e07240948b03150a15ac0c880a1933a2a72018c03100060144013817902d201d400281bf1102220c74b87e71906028c5548ac3148a2b340e48ac50ad60644141403180a2009c0bc8075000a15fc0188af71622293c0948a8502921d1454e403180a205e40b48075000a06fc06780310142063454c40cf80ea0144013817902d206fc44287bb11061f9c0a48993080e190c16585030c3e1d543a986d10e1e04dc78940a1800a01d4028817902d206fc018843d02d206fc01888850f76140c0508237015902863a28099948207244788ceb153500c64408e971a45009e03a8051000a009c912922902f2137c1438031162e2c443978a4e8063000c0ab831716ae076c2c084fb097e2aa2013c051006201d4002802715ee2c5c588854f08f22df411e8a84804f01d4002802702220a1c2a781db0131))))) (q (q (q (ReplayFast.packedGroup 6 0x29e41198ab683d721e42bf81eb15422a9425a8a7683d706347a18b211d822c8a0d3c1a703b70d7c0c680c50fbd00c60bc8030837f0cf489b41a794e224f4539403180620014031841b0cc2058a018c003012a05d4018419d94ae24f452a4031833a069c872853900c6293c0028b151626279c0188fdb15d202340d1419d833a069e0318ab2833b018c5358063033a2cec5ac881b06be03145179124833b018c2d381f516290646549823314f5063e09e83bc82e717242f086ba82d303741004163953a08bc542411f848e0b3c13640d996420624583404f82ea013c912922901b1013e0ba88d104b2013c1728f7f21961c9c9189137196e1a5c29b852d060a054c383811f02c6173c8f182d509b9058e2ca8b0709f625ec36882610eda1dbc3178518823f2bec6328a88809f29bc565832f0aa604ec123923906b604946418b23160e1fcc3fa87e71db6053c0468163009e047c576416399061fd440a87f30fce1fec092835b0af22bec273864313561a8c47484e31d59057e2ba8a40825304a453740d981b229ba0adc4fb12f504a6167812882ab320c7a18a9282530d7c465411f8a02047a021c6690a1500868c7834b143643ac4be8f750ca230bc2f485330dca19a402185731efe04e425982c50ece008208fc57908e20efc27a86a2822318c424480af10c20e9c28a8f4704f6019c4f88f7c81931c948b4404f83460e9c28a842f0bf64b2a014c16f0052000c521804f157612b4031811f156d013e0148003009e05d4555404f8052002400180050aa6018c55b8e8f0996223455e87c10e862ae40278aa902920792014c16f025204442bc802901120324222893d000a018c09181378662239a091cb0716424b3c17380d10f6204741bb8ef903ce1a6411181a911222b2c3938fff13e9032601481230191041611c8a9a819315443c280630af200145298aa124020d4c17b8b070a1a11c40648932811305bc0318089020a04a601481238662047e2bc88e68223018c082c17515b90226014855100c60224120844500c615e40028b25160e0d5c2868933134a032627c89bb15d902ae2a8808906f61e141a4859f054a0d5c49b91ff202a31ca044ca5309962962014c16f0052020c04480a182ea2b82044c0290106018c4a3408380c6001404187430ca232ea041c00510be018c04184f90e82140c92a92411bce295424185531d1e220c3f38e8b1792240a041c00510be09640318083148e2b7456f855317b60724441888515ae1f9c3dd8903241e023407c87a913fa2afc13f871715a61d4424183a703d5020e031800500ea2f6c44687c102fa020c04480d10f620ddc0a0823f0a521ea453d4089800a08e411f866914ed020e0be8063000a1ea4565407594a608fc3348a3e805305bc0ba806300ea00a45708b2316562ea42654029805201de57180050cd201da014c0050ade096401484f90a0202248a48ad30de2020a044c1ab00c6022406880a10aa6132c0688acb10824b3a044c063000a02142a984cb154219a4600402980c602245238add0aa62f6c2ee8881152a23140688029108207fa044c1ab06ae0c943bc806301120344050813b0aa62f6c009908f1106214433b87e70d82483c0f0825b060102865298a45047e210451f408986ae02142a98bdb211e22041248c7280eb018c00280750cd201440448ae3047e2c92044c063000a19a402880a101121d0203ac07515c1028603180050cd201440448a4715ba2b7c2a9819c811315e40508989055e11d459040838f3a0e9c63d80ab20821352031c0050006016c0bc865d1752018c5218abb0106022455e841b09b607d40564089800a016c0bc865d00c6000c5218abb095a0e6c1488aad09f213ec4dd8ab08107000c3da8ab880c7016c002865d02f2018c04181750836260432686590a96024405b8445127a022205bca73008e2c9a041c05b00c600140bc865d1752020c3bb8445127a022433081750b9602dc09e80c9020a042c1c68a9282170cc412381f6820b04f4198877714ee29ec7a18125048e1fcc8e7829e819304f45208a3f0762291205bc3310eee28f452e8a5b14c204ec0f18359048e23da041c05b00c6001432e817914ae2a9409d80830cc22a340ba8a730b963d0c1af8133159e1fcc092824718b64872041c00500b619740bc8ba9164e4acc4408e971e8602da031c00500b605e432e8ba90912018c198844501922964586819b01062f6a064c06306621114002805b02f219740648ba9020a2572064c05b02ea00140bc8a3d14ea29a4065829080c7016c0318367000a05e432e8ba9091215e45958a57021605d45398d15073a0b9489b91db1206483c8ef83071616023407c888109562694064410b800a016c0bc865d17522c9c37f8363016f05d45394063800a016c0bc865d175212240318445016e042c5538a59161a0d7c0cd89868217001402d81790cba0cc45d4810a816f001402d817900c6198405b8a3d14ea297452d8715202a033e09d877704bd02260028a5516122f7404440b782ea016a031c00500b619745528175177e29ca02dc05b000600145558661047629e202dc00500b602dc067841b0cba19840318a7d14c62b8454a832d1909018e00280b7019e198420d805b0af20c9403180af022215442228163002a047c4f5812304622a6a091cf7f0e4e07f434685fb1ffe) (ReplayFast.packedGroup 6 0x44031841b0cc20302008c16f00221e14021825900ea02b409480a5096d02b603a80110f0a00142b8804304b21dfc0568375010604a2056c0ad14de2c1c2248aa0815b154408281bf189501d60088785000a02bc021804704b215e405b8075014a02d443c8355016608fc0568aec816715e40218a7f015b140416c8c36814b02cc842897480eb00443c280b70086272c03a82390cf501d60218075000a15c414c81070166011c2bc855100860d54488815502ba322c393811d0176029408c82cb058a02b40da89f482331544192914f131902de00884450af200142b8804304b21dfc08c8b0706e22e240828083868e020c14c40118086011c00890eb128d00460088043016e051c0028043008e1d0c25b40b7802200143348b148023010c05b8011028f0ff45914011805215e40028571015e010c1a5878f12321b4407c8011023200862a6802082330c94534801515890086432849709f612e2008c259000a02bc48c897d008e0d2c2ef85c50e861dfc1b880211efe132427c80111fd604e408c40b7805215e40028043064a19a45398bb116462e8c00a924b04722b3c05d883f154902b61b889ce808705bc0568042816b120c46140ad804e018c56c40438086009c25080270662239c56e4043808e010c87580ac8087009c023859502d6010c5d984a10b3a220c74d89c480870014013865d0e86010a056c02715c1020e0f38b9302a1013611f8b20808f011c02680050cba2c840138adf047e19a45454047809a011c056800502de197404180b5105221445888475149e15ec4cd40b582de020c002865d02fa47e41a980b5047e2c4205acac7150a052454e40ad808e01340b7802701062b62048cb9b0b41011e02380b501220134002865d00790246048804c80eb08e452e4047816a01340318091037202d4023804d0a06018c2bc82db000a0d5461a8074808f018c05a804d000a0d2c50d8091015a06e4026834b000a198c50d80630af20b6c1928a130a0a1f1c0238823105202ec08e8e9710a241e423a8f4315962a84045879b193a02da056c57901f202b40318b88816b009c56c8027009a16540c0802714c6011c55f806315ba02442bf80050696286c07c80ad15ae02d423a9078816b0d2c50d81070cc602d407c8a7d14c622044418e97101e117c54a808b0f36043401281af016e04740ae82f905ba0cb40ca8268816f3a4442582fe815b15340f886f4812319a4002405b8532043441f404d8122154402d804d068e001450d80f9015a3204589805b01220134056800502de15441a38a1b01f23204538857f0662018c00a8acd1222322c05d883f034e169a056c0050aa2009c56f90dd11822144747866115b9016e0138091015a2a2c6228b2100b62c4a056c0910aa2013449e80ad12b605bc53540ad812224f40138ad8812301340b7802715c22c9c5398a131052214458a8063028e41e2026c04d033a293a026c027147600c481f870f012200a40268b130db2437416d890f117a0be440887bb04d607543a74091806200a458a404d95be24f456c40319fee009e0188027000a05d40bc804d009219a4027809114be2aec55b857f095a239a027c0b1009e079c19d8655040e2d3c024836b0a661e945d2900f0a5a14e4005845101be4652048c027000a0134058804f00ae0cec1b5877f03ce0c841228207032619a40bc8ba90122295452b8a4505a20cc436c8a34812300c40028179004e01343348175009e0244588832f0af6239c58a40918af2051c0ce8091146e02da027c36b01321a644c1404d806201340018a79047a2ada026c04f02f202b4026815b847a28fa026c04f000a009c3a189930006013458981c916061344176404d8aa6013c05680050ade3c4c368802713260b2c3a1817502b63a3c4408883110a3a5c3f387bb12060234026815f047a2a0a026c2931906013453885030ea1057e002856f1e261b4410a8539004e264c165874309a2068c566924120462b02056c005004e1d0c0bc81750062294c5378b211622036402384d11595013e018815f015a00c4094804f08ea05e45d4857b0b3e220c74d816306621e32027c179004e00c40278a5282c700c4546823d164502b6056803102bf000c53c8abb188a2ada056c031015a04a40a3c475014502b601880ad02532a1458a8c45162102b62bd8031014602b411e8a8c815b15443e5859f12762a2a051c0a3164502660f3833b00ae2d1a013c0310252009c0568005006a19a40fb4027804e04a4018800502f219a40af402782ea04a401392250aa600c400286690ade3c4c368816302b629a4583818d1535009e094809910be009a04cc129000a19a42a98031031e02645428233153902660188553025200140c7866901322f4452e40998252154c0a3803103b63a3c55188850a061eec04c418f9542076c537412982ea05e45d48191025229740188aa1031e07a49188a9d070a2a4a0f4c0ad03d22a8a094c237025107a686e81bf93c62302094c191006a063c19d8031156e29bc0df8b21226e2c440948aca837f23e486e4191975200c45918aa5031a29ca0c7c17503d6000c01888790cf607a40fe81e30402154419a8191037e063c0c68ab6840300c40af88790cf607d40f441fd88ee2a220c8c18d1621063e0f4877706be063c0c88aca83d700c40bc8ba902be000c0f580ad03ef)) (q (ReplayFast.packedGroup 6 0x220c3f3920f23b603fc07d8095014602b40ba80af852229ca056c57d0276154c197888111061f9c8ed920f01fe03ec04a80110156022456c8905162902ae531890514e5028e041857d00b604ec2a9832f0b3a220444187e723b6483c07f80fb012a001433480a30cba48a400881c701120512051c005010615f402d813b0aa60cbc2ce888111061f9c8ed920f01fe03ec04a88c5014619740ba80a594e229bc53587131d7d028e041857d00b604ec2a9832f0b3a220444187e723b6483c07f80fb012a22343e080110146022456c896d0025028e2aa8a62812b231474b877906c6227c8e090d91812061c24e405b8096016c048c0150121016e004804b012a020c2be80150146020c04a805a81470b948ef888117521672025c095010600545d4804a812b005404a8a4e812f00540028669147e08fc32e8a52812b00540028669147e018c11e8a52812305d451e4083808e020c0088b2b162e2f745ed4083814a0014334801100c62c9411e8a8e80eb2b8456782cd0025016e2be80510aa216744418e9b105a005452a4051802a295a025c04b148d01362be859d1106203c00a8a45148e28fc19f878f0da210e2025c325002a0ed42214047802a02b201ac3730bee06c474880d30591008e2658ab68043079c1b68cac802b008411d80050046198400a8a848047005458882410043013400ac015000a15c40018179001200a403180350042297c5318a6f14e606ac03a8a61047e016c52d4021806a018c00a80050ae2000c057802100120044011804b05f6016c5b980b500a214040238551028d014657880fd15d9012e01a8063002a05e45708add0aa2309a011c03500c600540028571000605e400480111746008c17d836d00962dcc0288b88809725d402580828047000c0118aaa806b018c014800502f219a40e38003000a19a40318179010a07ec00280af002a0024334803502f2018c88f808b12320e54042832504822b2c0d782d912d102160ff8adc80ef018c00284f90a0201dc3ce8aec808f00240238bf080ef001427c85010f3a014e11f8a7e806b0054002866900c605e401a854d17122b5a01ac0630006002401a8b8909f60144029832514f101460048865008f0dbc440403580c600a402340158022005458b4027802201da00ac01100062af40bc8ae3064a00242bc802900c629d4592801515a2009c5958551122208fc6458cf5151d009e008817915c6018c59280050cd224c2010c011004205e4001802715762af455c89671555009e0bc8027006a2c4c0bc8027006a01341ab84f3162901360bc8ad8806b00a403180a3006a29c456f80fd164d00d649e898915c1009e0bc801116562ca4571896302de29d2010c021000a05e40018669155629e411f865d156d00861a58009002200140458179143619a40b78b6b004e008401a865d021a0e542238ad913c20c9400481b305b646e48d34035800a19740138011000a05bc5b5866902f2096461790fd205a1a6c02389e106ae47e441488510dea00d47998b06808f298c1098adc8043009c002834b143603e40b7866902f215cc3be813f0022165403180510b2630bc36884cf0042011c2628549087e02140268ade810b140c4c481271ce9011e56b89891611009e008800502de05e45948a7515c6284c41488510cba0a9483c8b168013009c0048a9c804f00a40134009801205d40134035800a11a42418090801300d40238027001203040028085012a025c1324095804e0024008857d0cc202aa042c0270012011c01a80c1000a15f40428553012a167c0658c0d0472197460040cb8cc219a45d8408594ae197404240c186c20964523868b202a00142a98c6b211e23241cf846909f21f9c569920f120603e44698204812b04ec19283611102220c44687e70f82483c107837c808f011c0088275004d011e0028011004e0024023803514b24804586855106a6143458b857b17b6167c234819a808f00440028b2b004e05d40828ae2806b05bc013c02714ba011c0138035020e025453980c1147a15440028a6b00c629bc06585dc8183009c0238035020e02545398551000a05e45318239087629bc5388111073e299204ac361000a030451e85530d1631ac23a8094820f297c534810714e6312c12488b6820f29a452f80c1147a476c12487e4818300140bc8af914c5025632e8a6e808f011c013c095004e03042a88c271542018c54e40c1804e02540028aa5018229042a98c270cba2a82060c00502f226b2013c027012b015404a80b780c602960088b16812b02542a880b6812b015404a80a5018104163348bf28183154c05bc011031a2c9204ac055012a02b60088a58812b015404a80a5800a004432e8b2a812b05e404a801117721a0c284847504b902560088be68087010c52f407594d2111452f4047802229d2013caa70023000c013806300222aca013c003004d00c60f3837501a2088c3d882bd207d009e0088ab7002200c40138abb065615ec473403180222adc01380050cd200440f24027804e2aac008c0310022011c0138075216a018c04a8ad9162a293c1218ac680eb00c4023873b00ea02940568005016e48041208122816f02b40088a53016715ec09b40ad814a01d402380050e86251a052c031005212dc03ac027006200a456c4031802200c2021d20114d100460238043000a) (q (ReplayFast.packedGroup 6 0x122434a86a7086a0b0c19f830b061205fc0ba8111026207a41e884c70c621b147dd859300c2112c065842310ae05a47748c4d03a2075471341e982fe0db41c18305058627340ec81db11d207940ba833f09d6044428c86b30ee504de0ea8e2d08b23662098c76d0ede18c428c4111822219d409884c7026e138429081d11bfd04c612a813083cb05fc0f0c0fb047a025a0edc36d2119076610e8fd48393022c00041c786da13fa0d4c43711663d04065416b8c4a18ac02541378a42138471c40319d6e0242003c00702ea05aa003c13701f600c4353800682b70b64056403181a200c409b81a902b603ea0d4c031014604dc0e380ad01a21ec408e8373112206a407d81e706f104de11f81c68063071c0188136838f05d405a41bf964a2a8402a8a6e837306bc1ee8d66836b06944ee41b39bf607649168d42835f069c0d583f307b635720d5c3f707ea14c20d3c83524c60fe41f18e6083470a3c12582ee833b0b1c0c4419b8e1a3dec555419395c22aac36f8ad68323054c163418983120e8c47d856683130e8c0c483eb07a635720c4cd5507be392a0c3c3c920e218344af4183830e294c194818d012e06242c28b250e260b7c0c1418f8002052e2b1814a8313061c529818d160e0d54470818915962adc1b8831f16460b7c927418d9a12025a0c5ca53030f05ec04b418386ae40320c0c565100505c684a88ac82d702d411c80d282c7090405a415f8006024a0adc7b106ee1dfc0a080f31d4105560bb808882a3121c000414b890e16ba0a4c5bd2335051e43d8ab6828b034c06280fc827f08c40694137847e03ea057c0af01062fac0404129880a0002093c0a70001048e0498095016a028c2318090823f157c37041199bca072c69e4117883201041dc400380061baa088c003098104360018ece8213000c8f9410780063e5a082c00320dd03fe001905881fb000c53640fb80062a1a069c003153d032e001847c8183000c58240b780062db205ac00315b502ce0018bb6815f000c5d640ad80062ad2055c003123502960018b0e8147000c56440a180062c7a04bc003163102560018a508127000c58e409180062c6a044c00315d5020e0018b768103000c5a2407f80062d8a03bc00316a101d60018b3c80c7000c5b0405d80062d7a02dc00317a501461ab805c8043196c02b8020809b126c18d822880971e043c1838e8003000c000403d807a010a023c00311420002021c375207900f649490e28053179c31a40278b061de409d855f05e63a5c46291c1113e302486c84ef08ba2072011c3550abe0ca445687c70212208a00ac83109e2005438283eb1ca900561fb92868027000c33a881280231c8c1304009827a0cc43bb824722fa0562002cba10007000c0048063000a2aca004c00902ea0042004c009000a2adc52f872f0025004600280130022154c0118aaa8027001400a8a428023004455e400980222af4002c013007a009c0148009008615f400284f9137615a4031832f0aa62ba4238859f0786220c4468a6b239e1f040ba8be90295010e05b8028801300f401392010aa60044586857d00122b9c23889d08013004401e802724022c342be80290026018c3bb855302760f440048ad706ae10ec49b91ff252e143428786890b3e21c422988a505e6090c38f86bf10390026008803d004e4804586857d00120cbc2a9813b02ea010c1ce91dd1206483c541809301f602541794029807a009c002801309f2011c4dd857b00521404588847b146d00a60258aed15d200a43978344809700449574047807a009c9008b0700222c342be8475146d009e01e8027008e018c58a40478aa62c8c0088b2b184e132c0508a72807b009c02880150166294c0318a4e804f0054013833f000a19a42b7865d007a4894914878f219a045c3688015008e012c0ca823d1b620404583404782b6294a01ec0050026009c32e8047007a004458b8de70aa605d46138a6a807b140c014803d1bce1cbc5384047802a011c009404b94f6047c54140478a8226da01ec0110a062ca2013c0270026011c0028669009a016c03a865d0de200f401481b90aa60c64025807680eb013400286690026197403f405b809a001433480130cba115401e404d808e009c009914903161bc456c80050aa6004c014850114c62b4c18c87e900971f9417a4047800a19a400a865d14a6291c00a89bc8027002402d804d008e1de42be804b0276154c197859d11020204009808306ba091c84788190cee078436080ae802715f42a9859d1106004403a80ab239e02240098ad88103012c2a980470afa167444187e723b62204462832f02761de4026805b000a0024040865d01060d74123908f103219dc0f086c114d24894052408382ea2982040c04b0aa6011c2be859d111a1f0444088c500b60204601817d15b102060028669157e29ec11f865d1595012e02680910095011e02d804d008e0cbc2a9801115a229d40ba857b15c627540b8404d80b60204041804d01060d8c2bf8015001229145d48a570b3a423c89283311102280c33b80bb0536291c0f0905a810715fc09e8553065e12fc0c1859d01fe03ec04a8880809b020402d80050ade00243348015148a28fc1968097148e01341b3854d0db629349128a548103016c2bf8011008e154c040859c80b7020c2be805b0276154c197859d1102) (ReplayFast.packedGroup 6 0x1ba478c8fd30825018e031808d0cee3f6c035401b884e006a035c081234e01fa02ec0010116027c012401b80ba014a009c013003601bc823807502ee001c04b80df01a207242fb849300a60dcc0418379142e029c15a806b0f89029e7ea876901c5020e15b82b1057a478c45585bf009901d600d806f208e07242fb805302ee147c50b406f803604b40bb8007012e004c068837300de1fbc0f6868f0d263fac11182b1057a01d43188515178d01d60ba817701a203fc041406f803604ac0968177000e025c009816701a20dcc0a085f7105e0ebc24980e721f6029c05b8cb91dea0334316804d009604bc25e82bd1ffd006e0098177000603441b9801b00de3eec03a9197037a079c00280b3257100160ba817702760bbc002407582de05d40bb80030246006c037813501ea3eec4d3801302ce05dc003809701a20dcc0a0807504520c7405c844b115d02e60f7805300de04d407a80ed134e02e42fd8625033902e665a800080eb006c03791928037269c1b98177000e025c06880f319ae004c0b3816f028227dc1bc868f0d260c740f3801b00a6411c0a885fb058e039c05c80750c5608b424f91e3089a1d740e7407580ba062426684bb2425006e0bb8007012e0dcc1bc830713ee1a5406880f3002605d4001801b05de0ba4318807501da150c8c0928e803705dc003809706e60de40f389f70d261a540ba80050c6214546658c3b0f89004e0bb8007012e004c28d85190e762f643188101025a1f5400d8177000e025c009851b0256146431880cd039220ba00dc17700260344095812d0a32105c09380e68027004c0299047076e285c850401382ee001c04b80130e762f64318801b0203269c0b78f4b02ea05dc00180d106e604148cb810903ce0404174819f1b5e07546da401b82ee001c04b80130c62006c0d88ea902ee001c04b80130c62006c15882bd0ee206c42fb808b0251006e0bb8007012e0dcc4fb83790d2607b475485f6802704740bb8007012e03441b9815111c604ac009801b06f207b42fb882f092604ba009c177000605d407f816f000e025c71d801312e2031c083809282a305d40bb800302de048a083c0a10ab6024427b80c0800b041c0028e44810738dc0418d9c82130dcc0688007012e02440a88109060e1b048cb868f05c6175c1468493039217da0a8c24b01e50426048837302823d8c03a82e30bae428a03ac16f000e025c06380d102be04144d391a300ea001c04b80d106e6465c18e8307134e03cc66b80c7208e28540848489016e001c04b848900a605040b7816702a20a3c41b8f831321054637c84d28213014c073810912fe0a3c3b2805c82130f2c68b80cc80eb018c0a88ef300ea04248884151891e0544073927304ee0a3a0a8c631091e32e4227809b12fe332a09dc00717b2025a066c4230312014a061c0b50ac216340a885ae811324745fe405380a62b4c0bf808880a709040298a9715da08c453f80bf8cc20002029c053047e022406180be80a702fc044817b06ea022402987ab14fd014e066882502aa299452483290112247c4c6813b00a62dfa09dc089009220ac577870b158205f455640cd94922bc4044891f15da0554532813b06aa033209dc05300922ab2066d1cf0c01030e48f8aec817f2bcc000815514ca033409d83290ef20d5c0b991cd1192283433f81851d2a3ff406180bf07162bc43348a7e830b08fc0b940cd819a02220b9caed022205cc044817b15e229240138ae882e702240bb8a64828710d400041378a5e4b1a080c095015a040406041298bde332a088c65d0001037e31287290d2606c430b40db8cd20002066c17b149102de2198647043502ce1d3913480373eec7fd80b31f26006c213815480373e4c158806f220e431c1018133232628540a180f5003605dc20f80030d820c7489a8167089502ce7c982b107a2285402e40af8912000204cce370d5e38fa041c4591c5d01de08f80cc80db01b47f540498092000203ac0af0165018e19583350105018614e8d8280bb069c0d781ab0372356a010c17f0041016e2e081d68043016c0108061006313940004021822205d407e80210142057c198817900c21c3c60488c91d3600c490d8062806301843878c0911923a6c018815e80b705e4010809902ea057c03a805d00b6477405b40758042028403a88c900c21c3c75f407581320cec0f3836700ae22240af8061139a3a6c06d80750662480c03b89f50f121ca436c806281b747540af409982ea0184010815f0e1e026407e4021804223a40f080610e5a1cac094402186ce0184396872b0efe0aac01086950c8a0e0440480df02e500860018061056600840f04099812a03ec050818510ed008603083670676079c6058ecb01b6182c5a7809900423f32098c6c703960cca030c17f0006018404940ab8aca000a030c1370262018417289cd02ea157c04880ab015a03f426180a0825f23fc0e0812e826f26040f081e706760db402b888900c21dfc0cb82a90ba6036c5a7406182fe000c0ba80610262024c07e81970f7e0282098c17f02f20252088c9cd01590186000836d07060c14160822105860cfc185830902fe05d447481d903b627340f28695091213ac088856900c2039c05380f5104d0186244822111de3eec0b4806103a204da088c36d07060c1416089cd03b2076c47481e509d6)))) (q (q (ReplayFast.packedGroup 6 0x4243804f00861c3c000891f0b1a1c2c2b18c3f04ce13e402e817f00a22b6455f8a6313522b5a02ecacb14de2c444d48b0680a3337c0a6823f150a119c53d404f809e0144385817f13d61634000848704ce05fc450805d15b22a5456b80c5013901760008563090e30fc27c858d04ce228402e8a9d153600c406a405d818a08c4542809d15050146027817f0389013e2c6800102f6121c133817f0e1604cc45086690cc202c432a86670a66257c81e8303061e0d3c103902b030e3e7409c860f019a03740278a6314c229cc51e82d30c01013e02780511a36017411b82cb152a2a7440b8a4080a30144565404f835a03145504009819205a402780fb0216034c0f180fd014a000c049813f06d603ac05681450012028c2e58233012d04fe09f80b4821703ec08580b501f6000420d823f012d042e000874301260dd405280fd02f2008407580950146042c056404f82d205bc0ac816f0002013c0b1416f8002198404b823701a503260b4817700020ddc00380970b8603242e0840482db145c2424169800205b454781690cc22c920b4c16904822b8a0b6c16904762b8a0b4c17f0141056604b8b8b0141055e66f8a62810b000c00081110cd205fc04280010cd2044412092ce824b1b3c1c741078eae020207cc7c90d1a069206ac4970b1d030e24080008153002c1dc409d8b12041c24b8125006213a40ac40779d0e39f43548e8880a32c4479a81250062361200cc00102ae0d8c03b8019013a05fc02891ff21b219840548fdf0fca208c45b81711b2502a63c8867f037d027603b817b02fe014400086610482294a03bc17b013a030c0bd809d1486000405880770152135a04ec001013a01dc06a866104822ada06ac3630b16055c06a92d30f31035600080b101521e4433f8661037d02a6125834100ae079c054836d0b36081a04ec55f066e05fc00086610dc62b7200cc17b013a29140bf91d500a2232400c409d866202740bf856d00a1030e0bf8a46813b447c0bd8a4e80ef05ec03b911f0e7e293a03bc00102f629148ea86611192429c5654019981200040bd8019104a05f48538661159500668ea801880a3014456f809d1a4901460bd8a4701b62b8475b88b7118a2b640288ae3256e44745318005152901460bb858d01b62b840bd8a4724022b5c03b8ad909f2000405886d901aa03e446c8eb7117a1eec45b8e970fc20dc424a87a515ba1c3c028874c80ef036c570817b148e480456b88fd02ee298c03b80c315c502760bd8a4701b62b840ab8001090e158c9008ad70a26475461f88c90fe62b8c86c889f0cee02ec0778ad91df20db43f0407180e202720afd26d02be0a2a0b3c7750ee6055435d415fa5263c620adc48b0a2e229c32087b902ab1b0c29e415199561e9a0a0ce13038237da09dce0f038237ca09ac3d10c45032e1e880ca825b0f441d0412b87a20f12029c3ef00a504a63108052824f0fc4029412387da014a08bc47300a504561f5805282270fa4029410987ea014a083c4fd00a504161f2805282030f8c02940ff87c2014a079c3df00a503b61ee805281cb0f6c02940df87b2014a068c3d700a5031e1ea805281830f4c02940b987ee014a05bc3f300a5014630e8052809b0134028400986b60022059c3e9035102ae87081b4814f03940b440298c1200a204fc0ab1859020e2f2811681030604001407f863e000a03ac337111501be02589ee80d7084415140639e6a4aec00a4017802e044a030c3e700a50076150801d0229017602e80611b0e0a546cd4061852e018202ecd811b29003e007801700f9014671e86ad1c65007600e801701ad005600a842900a5013635786ab1c6900d63f88c9280630efc029401380260a1456f401385be0b5c55f400582ee001c04b80af02ea05dc0688373002600c407f8035000a0bc471b8d9d08b238bc7dd8f8706f100d60bb800302ea05bc06880130f6200c407f8035011a014201ac177006203440098091000a001c04b80c706e605b429c852d0a6e039c5058035079a4114026805d08321144000405d80a63b9c28f90f100ca2f3a026cded105e014c28f90f103f100d60688373002605b429c8a0b02ee001c04b80e7006205d40488005018e03fc29d85370d7649cc0b48c33006a37b441780530732147c8788e691cfe0f7473a403586e6050413c821d01c500c61b980d1002605b429b8177000e025c03180e7006a031c035869300de0134007801700ba01f4318803105c6431c07140319e561db401890ce80bb49cc073404d81a20dcc009816d0a72018c5058177000e025c01a80c70a6e039c0a0882f00ba002c032915d062a166c18a809700d61a4c0378f2b00ea01343678fd301c501d631580e280df1bdc374804c806b05dc0ba80b502ee034403180e706e605d401a82e9219e079c80580fb1dae02b201ac37301a205dc0b780130f6205b404a815f014205dc05683570aee14dc0bb8007012e03448ff920100021e64060808b013e139433b8075006a1012031c0d100261ec40b7817502ee000c046806300de014203ac6e70021014604980b50142014404a406f82b602d2031c0e106e60344009816d0aee14dc3d8816f02ea05dc0038097018e01ac347806f020a018a037c2e3226640747dd84990c5617ac0664063812e01ac031815e80d708a435d889b062a0c1c312862b009a) (ReplayFast.packedGroup 6 0x198403e927300ca031a07fca6315b2193c55f40c781c6018c063860300c230ac35980af0032036c78140e5953a015453540c7800a018403180411fb20374108806100c630ac33080411fb2037411380070711018e03080af00c63eac07340638e1202bc03180c70212040473140c79abe03946b240639ad21c2473480f3015e39d2030c063015e038402992bb00c1018e057803f00010186057806300c102be0578004808703f40218800818b1d8c3158124816f372c0608dd280c30184062403f8032114429c803e80ff03ec0c8405380a601fc02980b71aa603046ad40b780a603cc08a8e4880c3018405b80fe80c3031c07280611c95031e72880c71cc103fe06280ff0246391a062c0c51c9e39240768e54818b031472f80d11ce1031606081131cc9000e06280028113022400140f981f2000a09ac16d000504c60ad800282533bac0014117842e000a086c1370005011e02380028087010c001410b914e000a07ec95f0005036e61f8002813f0594001409da07a000a04cc91f0005025e4b5800281171c0c0014079a592000a03bcbfd000501c6777800280d3144c001405b8a22000a026c5170005012e2c68002809311fc001403f8b5e000a01bc5a9000500662b18002800b008c00c8117003204a400180050002121c73b4019800605ec0bf8177006e0434120800301b600042438a4714c62b8400c874b02d2002456b8adf2402418c55588b700923a5c7a18a94806f000c0008487000a05fc28b804b01fa00dc034836d00ae038c2ae803f210a092c2cd404b800616940008487000a145c0bf8069006e025c00181a50c821f2201bc00300e200dc0038517000a000424386a702ee015c03c816901fa0db40d88f0300b6012c0268ea302ae01dc4bc8e9480ef027c336404d84a20bc4026405b8002199c02d8077047a00ea03cc003006e000400380710b4a06945fe86410a96199c13e4071800600dc0038517000a0004243806980260bbc04c403d8b4a000a01bc003000a00042438177006e01ec03c803d02fe02740db81bd0116184c01292bd00d214dc099807700e21dcc3b582e9050209cc07b409d800600f401b8079013a03f4800858d24c10276001803d006e03740bf836d1df209f201ec003000a0004243860f199600041d484b30006000424385630d4e00f2034c18f000500f60018c3f1d9100de00180050002121c7dd801a805300dc03440058006001401e802900021a9c10b858d02150016001803d005200042438131000a0274070844f084102760018487018a039a002c003005200040a58003017605fc04e80050b1a05a433f9075195104c604e8607014b3e7c7dd8226807b1a9c01e809d014a1e44085403d807a0274353867f014b000c0b480090b1a029201ec0030052000424392bb1d0239e40728e6c8053000c04e8001090e00f401490e302d219fc08b8e788053000c28b841d007a1a9c000809d090e438c0b48131005204d433f81d31c0d04c60018001090e04c409acd6d0d5a3592098c00321c605a433f81cb1c4100f6353809d000a00f47fa410d800e09f201ec003007a042a04ec1390006043435380fd0f221634004809c821b000c35380fd008e16344af81a50c0a33bc31a40a586ea0292034c0692141042e3018f0281fb000c0b4817f02ee03f411c80ee81fb000c0bb817f14ba2a5411f8a770032036c55240fb82ee000a075c17b0005019e0338fea8193032400140df8b5a000a06cc065113103563e291e11a81025e2f680e28007000c04b40b586560d5c1be91a7104a148c9534097816a025c11d80fa812f02fc120809681a7216c09a40cf836e314c863407f821203940308d4e806b01fc01a40c98b5a0332062c47f0ac6106420e85af01c214e477740b190662164065409d814a17841ba863d013a1e82056c1bb02cd02962f08310814738fc71480d11c5d009e8a38b27004e2952050c659000102763018f890c65014e0298e4f1aa204047234053813a014c06f8e5e813b35640638d60812b04ec060814081271aec03680cc8123068c17840858ed2082203fc07f018203cc6ab407f9abe0454726405d82a21e92028ce331c4a034471540359ca6359406f8e6280431564585400782fe000e01080a30006024c052800701a6001407e8c8302f21fcc8ea8094800f001c11780fa8043000c049803506720b841258179004205d404a80d3173e03f201ac0030126029405680510012024436c802101a605e40ba809501fa05143c3835f00690146056800701f6000c049805d00a20d840bc80cf0129017680a80518042034a003c007000219a40494007814a001c0508179012a01440518021120e034a028c179012a02849698c02800f02fc0118791001202440528179000e025407e80510146043402e80ad1d6e3eb43ff405d800e03f402480d3132a0582028c00701fa05e404a802103ea034a027c2630261008e0278a6f00a22c4402e81690012008c590807f159623844aa8147160d01fe000809700a2008c3348a8915ba0dc45ef807f14a62adc11880d909a22a8202ecb1114de025c0bd8a53010a009c591405182fe025a011c0230319013e0bb809680472c8c56e879100122c841aa818b121e013c2538b110b0a0b7c011404f95ba1e440048b2103062c42004c1690192002401ec001009e0144333803c80a3)) (q (ReplayFast.packedGroup 6 0x19742209251009e00fc2a44029808e01440118028808f00140208046809301240288023019a35041d484b280a703940b44051800a01440268041015e1aec06c86610cb2410c07140418012189c316804080a301342638004809b0184023c00b008d009620c808300260182011c04d00460144012874700923e7c073403f80ae1292012c03f009a014402980230e8e18542ae4023809a014401f8053004a01247dd805d081a008a02ec0710a72045a029c607080201c4217862f1fe500fe028804d0092014c200840b007d015e17780f501e221cc048405380a60132028c0e100a1014e02480110d76183426386a480a300947dd812e8083101431a40238082008a012c02500ba30ea012c04d00be014402480530b7a210c04d805700e214fc2188025002a410c41791e101f6093407b8731055a04ca012c5bd078e210c306800b004a068486680490d7602040a44025813601c4218853f00ae001c17882ef03321cc41568ded0049014e026804900a617b41c7405f8092181c20085e7071e014e217809b02510146026804900a2014c02ec6610009014e61d927300290146026840d00e5013602692d725763e2c2ae404da5763e2c071404780261472020c1b313ae1abc08c40358016036a018c42100a50076004800b00c1004600880070096002400e86b305e202ac0008661219a000c0e1401d8096004400380990012007403b82eb13ba035200ec0c30d761a440dd8057009603ac008800701321e7c00080190cb2198432e840500de0d34365811a802303ec0508057009603ac0088007013e02643bf8009018603e4177801d0d1a1a44359838f049e00c404e830300f21b1401a804101ce00dc4c7404180ae0a84049803988960eea01ac04b01322774004800705de00043308038806300743468691071e093c08386b30096026407c89dd0012001c177801100ae1dfc061879f02aa1b2401883410ce600dc225806f010e00d401cd2730f8900d604980e68063012c02e915b1e2900760048007009603e417780eb0022027c04c80c301fa1e9c35d830d0606189c20e81071dda3e84144801d0136039a00dc0030001004604b80008013011c018803900220b8c165803502220004004866109d601045708aab00364804053886115ad01064cb810e80730b2c44d867701d6004401a81110012295c05a8a46806b0b94018c10b0bd204c200dcaab032a29f2008c0c3001618c40888011017a03ec44d80ad0cee0b2c00d803102d1006e44d867701f6001c07f8168802303ec04586d1002205a400d800b0c621dcc1658111113619dc018c0b5159e2c543278a728037044400380eb15c2226c33b8bcd00362cfa008c0bf0021006e5a1864f165900460008011011a04d429c8071018618c461d80cf01c5004604686310016030c00d80e700da226a007c55f066e1ddc2c2813d0e260d8c08f9053256e225c46488cf0fce28343fc807502b9002e06f800b0ed20134034800f1f9e004473b8d65024e01f47294011806201f40084031822a044c6b540119aae02e472c400f8016013406f8769005201a402080388017037c026805125760004005806901d600140888661006200d40079045128602140088a8d1dae2aea008c03100120144026800100d20014330800b257600d482280eb001e250c04280fb03220d5c31586250f221d743b1800701c20374094853f085e003400880c500be066c50082110c022902018c04d000201a4002866100a2044407592bb0ec6002c0038ad9006200d40079045128602140c982051b790046162801117390146026800b00a203347c58d4080a33f3c026800b007101166e981131bad002e00080690082002c06f8089009a00a2005c0fb001500363018f9880170134034806301be0134034926f008a00dc041805100160034815875d007a015c073800501ae05ac3128b750a921b340e181bd043e0b0a044c069009a01f203fc0b71b9d01460a9804d00d249bc0284079a386057a035c05b00f1014606f805080c7110492f405180a2411c7e380288073018c01c4051a08e0144031c0950182044c7354051a08e00e672980c71ced00a601c8063005203cc6b540399cee398c0828d64805303b40314013800200a40918007015e01a402d806b002621ec178825101520142009c05b00d202bc003812300d6004c09280dd00fe00040848129085e14fc04480651dce32d42f480390d7603640aa82a706da24ac16186ef05e100e602d8069015e001c091806b02120004094853f024a02240328ee7196a2664053842f086a129c8d781f3012a074401c8101014502567298e4d01da3962044c05b00d202bc003812300d6004c00080950112001204ac125000202bc035806900b601fc06e80070246004c06880ef0cc249cc0538095179503be35088a9038d034605786bb0009004e177801301a20142035c12501ba01a402d863b00021acc2f086390c12089c330803d0b621e8407d800700d603ba092c0af0246016c01a41098212048e057805b257600147d286ba82130384057805b006a00a4000410184b20bc2068c2ef002602a204ac1d50129031e0688e6280530ecc02d803d00ae00a2054c0a90182044c71640a99c4e03b4711407d9e1a0f242de80a88083105c02090a08087010c34d40639cd602e46af4061800201840318041000a) (q (ReplayFast.packedGroup 5 0xe0028661009a00240b480eb01f602bc0018013002a016c005808d0035002e026800500120ca40068fdb0fca2c9c0058b14802b03ec00280af009a004c0018661001205a407580170032005466d801b81ce02ec44f8897004e1fcc01d801f16061ecc5894015800a01340578c530006005401886b30149006607d8005002605a402a804d00120484029800f1549005e002804d015e0e9c00b806b002a1bbc0204017809a0e9c02d80eb015e000c016801721f500364c58021029d002e46290b280070074030801b004a02bc00e80e100c2002c73a8e771af6008c0018019001a016420f8e63011e17e4095883d0fb207546fd89d3201e3cbc6e082591cf600bc07484af0205008e00e811d015e03ec030800500221aec01188a302d1002e057801d01ba002a012c0af003a03746d2800b004a007606e801d009a105c20e807b015e03840148e771ca636946bd81430066176c057812d10661f4489781d503e643546fd402988b236ac6b780291b3d0076026840d082e10740578e631c9a39ac014801c804b006c030400b804a002c01581cd1b2d00ae00c8025001611640e68e14804b0064012400b8032002c012cdab08b239aa005c019009a107c03284b10016368c22b8dad0c1e1a74012400b8032013420f8065096228a422c81d51bf217cc64b860f001500960ea80a6803b03846bb4019809a10242078403002b001400a86ba801b077471b400b88b639b2001c003015e374a001c0010006372c005800d0032373c07980251a690066006800b2575003600580031b96375c05c80ed1a6a1d1c6e7400b8006372c0058d350e8e373c22c80dd1b11002e00581df1bad002e0018dcb0802373c00581170096115c0068dd8800700ac000801908d2000c6ec8ff5006a0032001c02b000200dc0018d3508ae072c00e8dce806f00ac1cb8469022a01fc1e68d34802b0054033841e805b016c0868ef6805700dc016802a806f375c0148d72805b1abc6eb402b81c211a40228dd71a6a0004016843501623d42014c6af0165002e00083a907fe105c20a8411075600f402d8c5918ba00e400080290946002a014c53f082a375c1ff8dcf0bf2000421a84111ba6115c6ec803d006e016c62c90d1094a37742e385cd1e9e010c6ed86a70bb21cf406980ca803b3eec6e34013803a29c40b4801314e60da453540238046004e3c280128047001c5318a73005200ac5348023092229aa015c0eb00c200044dd8a3c80530184008816880470074538401380021974539400b80a2008c02380c901be014401480470026001400380110016008c00c803d098e1aec33086a50c1e01248398c3b0056) (ReplayFast.packedGroup 2 0x8003000e03ec5318003000e002c570800d009a001456c8011001205a40078ade801b000c00380eb148d000e001804d000a0044004865d001a03ac07d8169147a295c52a8a4d06ae162c1c38557249e291445b8c0f0596477c520400d809a016c00b40038006002e32e80048007013400180110009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35525 : (runProg 6 (evenMask 217) (s35525,get4 s35525 0) p35525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h39 h64 h72 h76 h80 h88 h103 h107 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s35525 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u118 Z1131 118),Z4608,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1847,Z6046,Z1847,Z1847⟩,⟨(R u49 Z2591 49),(R (R Z7551 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3758,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1349,(R (R Z4957 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2068,Z6420,Z2068,Z2068⟩,⟨Z2796,(R (R Z7829 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z478,(R (R Z4079 u12 12) u76 76),Z478,Z478⟩,⟨(R u29 Z1483 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2247,Z6632,Z2247,Z2247⟩,Z2992⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4314,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u80 Z1644 80),Z5493,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7055,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,(R Z4684 u107 107),Z1193,Z1193⟩,⟨Z1866,Z6130,Z1866,Z1866⟩,⟨(R u20 Z2647 20),(R (R Z7629 u64 64) u128 128),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u72 Z277 72),Z3843,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1382,(R (R Z4975 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u109 Z2116 109),Z6506,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2837 u103 103)⟩,⟨⟨Z529,(R (R Z4106 u12 12) u76 76),Z529,Z529⟩,⟨(R u93 Z1499 93),(R (R Z5051 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2294 u76 76),Z6690,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3026⟩,⟨⟨(R Z931 u84 84),Z4388,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1735,(R Z5693 u107 107),Z1735,Z1735⟩,⟨(R (R Z2460 u16 16) u64 64),Z7138,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R Z4907 u12 12) u76 76),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R u118 Z1956 118),Z6212,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7729 u64 64) u128 128),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z317,Z3878,Z317,Z317⟩,⟨Z1408,(R (R Z4992 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2170,(R (R Z6565 u64 64) u128 128),Z2170,Z2170⟩,(R u49 Z2908 49)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4132,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z5137,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z6807,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3056⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z4466,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u39 Z1782 39),(R Z5841 u107 107),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2508 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,(R (R Z4925 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u39 Z1998 39),Z6352,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u118 Z2776 118),Z7770,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4056 u12 12) u76 76),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1440,(R (R Z5010 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2191,Z6596,Z2191,Z2191⟩,Z2968⟩,⟨⟨Z750,Z4186,Z750,Z750⟩,⟨(R u29 Z1568 29),Z5184,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2356 109),Z6856,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3088⟩,⟨⟨Z1042,Z4548,Z1042,Z1042⟩,⟨Z1826,Z5974,Z1826,Z1826⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7492,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,(R Z4651 u107 107),Z1148,Z1148⟩,⟨Z1851,Z6066,Z1851,Z1851⟩,⟨(R u113 Z2605 113),Z7582,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,(R (R Z4962 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u72 Z2072 72),Z6428,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u39 Z2804 39),(R (R Z7851 u64 64) u128 128),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z495,(R (R Z4087 u12 12) u76 76),Z495,Z495⟩,⟨(R u93 Z1487 93),(R (R Z5039 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2254,Z6648,Z2254,Z2254⟩,Z2996⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4332,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7067 u64 64) u128 128),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1198 u88 88),(R Z4692 u107 107),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1870,Z6140,Z1870,Z1870⟩,⟨Z2662,(R (R Z7696 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u72 Z285 72),Z3854,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1388,(R (R Z4979 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2145,Z6518,Z2145,Z2145⟩,Z2846⟩,⟨⟨(R Z536 u12 12),(R (R Z4111 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1503 29),(R (R Z5055 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2302 45),Z6704,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3034⟩,⟨⟨Z936,Z4416,Z936,Z936⟩,⟨Z1750,Z5701,Z1750,Z1750⟩,⟨(R u80 Z2474 80),(R (R Z7157 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1278,(R (R Z4911 u12 12) u76 76),Z1278,Z1278⟩,⟨Z1963,Z6238,Z1963,Z1963⟩,⟨(R u113 Z2720 113),Z7734,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3882,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1412,(R (R Z4997 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2175,Z6569,Z2175,Z2175⟩,(R u113 Z2933 113)⟩,⟨⟨Z688,Z4148,Z688,Z688⟩,⟨(R u93 Z1535 93),Z5147,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3068⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z4491 u107 107),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R (R Z1812 u103 103) u107 107),Z5852,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2513 113),(R (R Z7352 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1328,(R (R Z4930 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2030,Z6378,Z2030,Z2030⟩,⟨(R u118 Z2780 118),(R (R Z7781 u64 64) u128 128),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4066 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z5015 u12 12) u76 76) u107 107),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2199,(R (R Z6600 u64 64) u128 128),Z2199,Z2199⟩,Z2976⟩,⟨⟨(R u80 Z759 80),Z4204,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1582 93),Z5278,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2360 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3098⟩,⟨⟨(R u93 Z1076 93),Z4564,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5992,Z1830,Z1830⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7500 u64 64) u128 128),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1154 24),Z4660,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1855,Z6080,Z1855,Z1855⟩,⟨(R u113 Z2615 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z256,Z3773,Z256,Z256⟩,⟨Z1359,(R (R Z4966 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u72 Z2076 72),Z6444,(R u72 Z2076 72),(R u72 Z2076 72)⟩,Z2818⟩,⟨⟨Z505,(R (R Z4096 u12 12) u76 76),Z505,Z505⟩,⟨(R u93 Z1491 93),(R (R (R Z5043 u12 12) u76 76) u107 107),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2279,(R (R Z6652 u64 64) u128 128),Z2279,Z2279⟩,Z3002⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4344,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5558,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2424 109),(R (R Z7094 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1203 24),Z4719,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z1906 109),Z6156,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2671,Z7705,Z2671,Z2671⟩⟩,⟨⟨(R u72 Z289 72),Z3863,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1394,(R (R Z4984 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2154,(R (R Z6532 u64 64) u128 128),Z2154,Z2154⟩,(R (R Z2861 u54 54) u64 64)⟩,⟨⟨(R (R Z560 u76 76) u107 107),(R (R Z4115 u12 12) u76 76),(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R u29 Z1507 29),Z5092,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3047⟩,⟨⟨Z980,Z4435,Z980,Z980⟩,⟨Z1755,(R Z5732 u107 107),Z1755,Z1755⟩,⟨(R u49 Z2492 49),(R (R Z7214 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,Z6258,Z1972,Z1972⟩,⟨(R u118 Z2768 118),Z7742,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u72 Z334 72),Z3886,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1417,(R (R Z5001 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2179,Z6576,Z2179,Z2179⟩,Z2946⟩,⟨⟨(R u80 Z708 80),Z4163,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1554 29),Z5160,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2332 45),Z6840,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z4512,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1818,(R Z5859 u107 107),Z1818,Z1818⟩,⟨(R u113 Z2517 113),Z7370,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3725,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1336,(R (R Z4934 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u39 Z2035 39),(R (R Z6400 u64 64) u128 128),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u118 Z2784 118),Z7797,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4071 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5019 u12 12) u76 76),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2209,Z6608,Z2209,Z2209⟩,Z2984⟩,⟨⟨(R u80 Z806 80),Z4220,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1592 93),Z5309,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),Z6907,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3102⟩,⟨⟨Z1091,Z4583,Z1091,Z1091⟩,⟨Z1834,Z6006,Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1164,Z4668,Z1164,Z1164⟩,⟨Z1860,Z6118,Z1860,Z1860⟩,⟨Z2628,(R (R Z7611 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R Z270 u8 8),Z3801,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1370,(R (R Z4970 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u45 Z2089 45),Z6498,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2831⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4100 u12 12) u76 76) u107 107),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6664,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3011⟩,⟨⟨Z926,Z4374,Z926,Z926⟩,⟨Z1723,Z5633,Z1723,Z1723⟩,⟨(R Z2456 u64 64),Z7122,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1210 24),Z4730,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z1945 u54 54),Z6184,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z2678 u84 84),Z7715,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z298,Z3874,Z298,Z298⟩,⟨Z1401,(R (R Z4988 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2159,Z6544,Z2159,Z2159⟩,(R u118 Z2878 118)⟩,⟨⟨Z618,(R (R Z4119 u12 12) u76 76),Z618,Z618⟩,⟨(R u93 Z1527 93),Z5101,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z6795,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3051 u107 107)⟩,⟨⟨(R Z984 u84 84),Z4444,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1762,Z5749,Z1762,Z1762⟩,⟨(R u49 Z2502 49),Z7249,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3691,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,(R (R Z4920 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u39 Z1984 39),(R (R Z6290 u64 64) u128 128),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u118 Z2772 118),(R (R Z7758 u64 64) u128 128),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4052 u12 12) u76 76),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u20 Z1424 20),(R (R (R Z5006 u12 12) u76 76) u107 107),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2185,Z6588,Z2185,Z2185⟩,Z2959⟩,⟨⟨(R Z745 u16 16),Z4176,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5180 u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2336 45),Z6848,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3081⟩,⟨⟨(R u20 Z1005 20),Z4527,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1822,Z5919,Z1822,Z1822⟩,⟨(R u49 Z2524 49),(R (R Z7394 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3737,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1345,(R (R Z4953 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2044,Z6412,Z2044,Z2044⟩,⟨(R u39 Z2790 39),(R (R Z7814 u64 64) u128 128),(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨Z459,(R (R Z4075 u12 12) u76 76),Z459,Z459⟩,⟨(R u29 Z1473 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2242,(R (R Z6626 u64 64) u128 128),Z2242,Z2242⟩,Z2988⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4247,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1604,Z5462,Z1604,Z1604⟩,⟨(R u45 Z2383 45),Z7009,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u24 Z1107 24),Z4595,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1838,(R (R Z6026 u64 64) u128 128),Z1838,Z1838⟩,⟨(R u49 Z2578 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3506,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u118 Z1139 118),Z4615,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1848,Z6050,Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z7553,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3759,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1350,(R (R Z4959 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u72 Z2069 72),Z6422,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u39 Z2797 39),(R (R Z7831 u64 64) u128 128),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4080 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1484 93),(R (R (R Z5036 u12 12) u76 76) u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2248,Z6640,Z2248,Z2248⟩,Z2993⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4318,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5495 u107 107),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2394 45),Z7057,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1195 u88 88),(R Z4687 u107 107),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1867,Z6134,Z1867,Z1867⟩,⟨Z2649,Z7688,Z2649,Z2649⟩⟩,⟨⟨Z282,Z3847,Z282,Z282⟩,⟨Z1383,(R (R Z4976 u12 12) u76 76),Z1383,Z1383⟩,⟨(R u109 Z2128 109),Z6508,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2838 u103 103)⟩,⟨⟨Z530,(R (R Z4107 u12 12) u76 76),Z530,Z530⟩,⟨Z1500,(R (R Z5052 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u45 Z2297 45),Z6692,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3029⟩,⟨⟨(R Z932 u84 84),(R Z4400 u107 107),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,(R Z5694 u107 107),Z1736,Z1736⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7144 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R (R Z4908 u12 12) u76 76),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z1957,Z6218,Z1957,Z1957⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7731 u64 64) u128 128),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u39 Z318 39),Z3879,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1409,(R (R Z4993 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2171,(R (R Z6566 u64 64) u128 128),Z2171,Z2171⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4134,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5142 u107 107),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z6810,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3060⟩,⟨⟨(R u20 Z991 20),Z4468,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u39 Z1783 39),Z5844,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2509 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1322,(R (R Z4926 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u39 Z1999 39),Z6358,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u118 Z2777 118),(R (R Z7775 u64 64) u128 128),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4062 u12 12) u76 76),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1443,(R (R Z5011 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2192,(R (R Z6597 u64 64) u128 128),Z2192,Z2192⟩,Z2970⟩,⟨⟨(R u80 Z755 80),Z4188,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1569 29),Z5186,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2357 109),Z6857,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3092⟩,⟨⟨(R u29 Z1044 29),Z4552,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z5976,Z1827,Z1827⟩,⟨(R u113 Z2550 113),Z7494,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1149 24),(R Z4652 u107 107),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1852,Z6068,Z1852,Z1852⟩,⟨(R u113 Z2612 113),Z7586,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,Z3763,Z244,Z244⟩,⟨Z1356,(R (R Z4963 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2073,Z6434,Z2073,Z2073⟩,(R u39 Z2807 39)⟩,⟨⟨Z502,(R (R Z4088 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1488 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2256,(R (R Z6649 u64 64) u128 128),Z2256,Z2256⟩,Z2997⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4334,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5526 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2398 45),Z7084,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1199 u88 88),Z4714,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6146,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2665,Z7697,Z2665,Z2665⟩⟩,⟨⟨(R u72 Z286 72),Z3856,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1390,(R (R Z4980 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2150,Z6520,Z2150,Z2150⟩,(R u24 Z2847 24)⟩,⟨⟨Z550,(R (R Z4112 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1504 29),(R (R Z5056 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),(R (R Z6706 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3038⟩,⟨⟨(R u20 Z941 20),Z4418,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1751,Z5708,Z1751,Z1751⟩,⟨(R u80 Z2476 80),(R (R Z7162 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u118 Z1967 118),Z6242,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2762 118),Z7735,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u72 Z329 72),Z3883,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1413,(R (R Z4998 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2176,Z6570,Z2176,Z2176⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z693 u16 16),Z4152,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1536 93),Z5148,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2329,Z6833,Z2329,Z2329⟩,Z3072⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z4492 u107 107),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5854 u107 107),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2514 113),(R (R Z7361 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1329,(R (R (R Z4931 u12 12) u76 76) u107 107),Z1329,Z1329⟩,⟨(R u39 Z2031 39),Z6386,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u118 Z2781 118),(R (R Z7786 u64 64) u128 128),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4067 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1462 u76 76),(R (R Z5016 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2203,Z6603,Z2203,Z2203⟩,Z2978⟩,⟨⟨(R u80 Z760 80),Z4212,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1583 93),(R Z5302 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2361 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u93 Z1077 93),(R Z4566 u107 107),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z5996,Z1831,Z1831⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7513,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1155 24),Z4663,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1856,Z6086,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z7599,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z264,Z3774,Z264,Z264⟩,⟨Z1360,(R (R Z4967 u12 12) u76 76),Z1360,Z1360⟩,⟨(R Z2077 u103 103),(R (R Z6446 u64 64) u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z2820⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4097 u12 12) u76 76) u107 107),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1492 93),(R (R (R Z5044 u12 12) u76 76) u107 107),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2280,Z6658,Z2280,Z2280⟩,Z3005⟩,⟨⟨Z883,Z4356,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5568,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2433 u103 103) u107 107),Z7096,(R (R Z2433 u103 103) u107 107),(R (R Z2433 u103 103) u107 107)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1205 24),Z4724,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z1920 u103 103),(R (R Z6168 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2675,Z7706,Z2675,Z2675⟩⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨Z1395,(R (R (R Z4985 u12 12) u76 76) u107 107),Z1395,Z1395⟩,⟨Z2156,Z6534,Z2156,Z2156⟩,(R u118 Z2867 118)⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R (R Z4116 u12 12) u76 76),(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R u29 Z1508 29),(R Z5096 u107 107),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2316 109),Z6739,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3048 u107 107)⟩,⟨⟨Z981,Z4436,Z981,Z981⟩,⟨Z1756,Z5736,Z1756,Z1756⟩,⟨(R u49 Z2493 49),Z7216,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),(R (R Z4917 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1980 39),Z6260,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u118 Z2769 118),(R (R Z7747 u64 64) u128 128),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z340,(R (R Z3898 u12 12) u76 76),Z340,Z340⟩,⟨(R u20 Z1418 20),(R (R Z5002 u12 12) u76 76),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2180,Z6578,Z2180,Z2180⟩,Z2947⟩,⟨⟨(R u80 Z710 80),Z4164,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1555 29),Z5163,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2333 45),Z6841,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z4516,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1819,Z5865,Z1819,Z1819⟩,⟨(R u113 Z2518 113),(R (R Z7376 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1337,(R (R Z4935 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u39 Z2036 39),Z6406,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u118 Z2785 118),Z7801,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4072 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2210,Z6614,Z2210,Z2210⟩,Z2985⟩,⟨⟨(R u80 Z807 80),Z4227,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1593 93),Z5441,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2365 109),(R (R Z6931 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1095,Z4584,Z1095,Z1095⟩,⟨Z1835,Z6008,Z1835,Z1835⟩,⟨(R u113 Z2558 113),Z7525,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,Z4672,Z1167,Z1167⟩,⟨Z1863,Z6120,Z1863,Z1863⟩,⟨Z2639,Z7612,Z2639,Z2639⟩⟩,⟨⟨(R Z273 u8 8),Z3823,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1376,(R (R Z4972 u12 12) u76 76),Z1376,Z1376⟩,⟨(R u45 Z2090 45),Z6500,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R Z2834 u103 103)⟩,⟨⟨(R Z511 u76 76),(R (R Z4101 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z5048 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6668,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3018⟩,⟨⟨Z927,Z4380,Z927,Z927⟩,⟨Z1729,Z5644,Z1729,Z1729⟩,⟨(R Z2457 u16 16),Z7126,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z4732,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1946,Z6190,Z1946,Z1946⟩,⟨(R Z2679 u84 84),(R (R Z7717 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1404,(R (R Z4989 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2164,Z6546,Z2164,Z2164⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4120 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R Z5109 u107 107),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2320 109),Z6799,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3052⟩,⟨⟨(R Z985 u84 84),(R Z4447 u107 107),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1763,(R Z5768 u107 107),Z1763,Z1763⟩,⟨(R u49 Z2505 49),Z7257,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3694,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1310,(R (R Z4922 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u39 Z1987 39),(R (R Z6291 u64 64) u128 128),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u118 Z2773 118),(R (R Z7765 u64 64) u128 128),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4053 u12 12) u76 76),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1426,(R (R Z5007 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2186,Z6590,Z2186,Z2186⟩,Z2961⟩,⟨⟨(R Z746 u16 16),Z4180,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5181 u107 107),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2337 45),Z6849,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3082⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R Z4531 u107 107),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1823,Z5939,Z1823,Z1823⟩,⟨(R u49 Z2525 49),(R (R Z7396 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3739,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1346,(R (R Z4954 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2047,Z6414,Z2047,Z2047⟩,⟨Z2791,(R (R Z7816 u64 64) u128 128),Z2791,Z2791⟩⟩,⟨⟨Z465,(R (R Z4076 u12 12) u76 76),Z465,Z465⟩,⟨(R u29 Z1475 29),(R (R Z5025 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2243,(R (R Z6627 u64 64) u128 128),Z2243,Z2243⟩,Z2989⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4248,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7015 u64 64) u128 128),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z1120 u54 54),Z4596,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1839,(R (R Z6028 u64 64) u128 128),Z1839,Z1839⟩,⟨(R u49 Z2586 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u118 Z1140 118),Z4616,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1849,Z6052,Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1353,(R (R (R Z4960 u12 12) u76 76) u107 107),Z1353,Z1353⟩,⟨Z2070,Z6424,Z2070,Z2070⟩,⟨(R u39 Z2801 39),(R (R Z7832 u64 64) u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z491,(R (R Z4083 u12 12) u76 76),Z491,Z491⟩,⟨(R u93 Z1485 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2250,Z6644,Z2250,Z2250⟩,Z2994⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4320,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,(R Z5497 u107 107),Z1659,Z1659⟩,⟨(R u45 Z2395 45),Z7059,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1196 u88 88),(R Z4688 u107 107),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1868,Z6136,Z1868,Z1868⟩,⟨Z2659,Z7689,Z2659,Z2659⟩⟩,⟨⟨Z283,Z3850,Z283,Z283⟩,⟨Z1384,(R (R Z4977 u12 12) u76 76),Z1384,Z1384⟩,⟨(R Z2133 u107 107),Z6510,(R Z2133 u107 107),(R Z2133 u107 107)⟩,(R Z2839 u103 103)⟩,⟨⟨Z531,(R (R Z4108 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1501 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2298 45),Z6696,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3030⟩,⟨⟨(R Z933 u84 84),Z4410,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1737,(R Z5697 u107 107),Z1737,Z1737⟩,⟨(R u80 Z2468 80),(R (R Z7151 u64 64) u128 128),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,(R (R Z4909 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u118 Z1960 118),Z6220,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R Z7732 u64 64) u128 128),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u39 Z320 39),Z3880,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1410,(R (R Z4995 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2172,(R (R Z6567 u64 64) u128 128),Z2172,Z2172⟩,(R u113 Z2927 113)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4136,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),Z5143,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),Z6811,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3062⟩,⟨⟨(R u20 Z992 20),Z4479,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1789,Z5845,Z1789,Z1789⟩,⟨(R u113 Z2511 113),Z7321,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1323,(R (R Z4927 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u39 Z2001 39),Z6366,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u118 Z2778 118),Z7776,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4063 u12 12) u76 76),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1446,(R (R Z5012 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2197,(R (R Z6598 u64 64) u128 128),Z2197,Z2197⟩,Z2973⟩,⟨⟨(R u80 Z756 80),Z4199,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1580 93),Z5254,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3093⟩,⟨⟨(R u29 Z1057 29),Z4553,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,Z5978,Z1828,Z1828⟩,⟨(R u113 Z2551 113),Z7495,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1151 24),Z4656,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1853,Z6070,Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z3764,Z247,Z247⟩,⟨Z1357,(R (R Z4964 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u72 Z2074 72),Z6436,(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z2815⟩,⟨⟨Z503,(R (R Z4094 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1489 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2259,(R (R Z6650 u64 64) u128 128),Z2259,Z2259⟩,Z2998⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4336,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5531,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2411 109),Z7086,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1200,Z4716,Z1200,Z1200⟩,⟨(R u45 Z1879 45),Z6148,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2666,Z7699,Z2666,Z2666⟩⟩,⟨⟨(R u72 Z287 72),Z3860,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1392,(R (R Z4981 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2151,Z6528,Z2151,Z2151⟩,(R u24 Z2850 24)⟩,⟨⟨Z555,(R (R Z4113 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1505 29),Z5062,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3043⟩,⟨⟨Z962,Z4420,Z962,Z962⟩,⟨Z1752,Z5720,Z1752,Z1752⟩,⟨(R u80 Z2479 80),(R (R Z7169 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3318⟩⟩,⟨⟨⟨Z87,Z3674,Z87,Z87⟩,⟨(R u93 Z1286 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1968,Z6250,Z1968,Z1968⟩,⟨(R u118 Z2763 118),(R (R Z7740 u64 64) u128 128),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u72 Z331 72),Z3884,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1414,(R (R Z4999 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2177,Z6571,Z2177,Z2177⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z694 u16 16),Z4155,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1552,Z5158,Z1552,Z1552⟩,⟨(R u45 Z2330 45),(R (R Z6838 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z4504,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R Z1814 u103 103),(R Z5856 u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2515 113),Z7362,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1330,(R (R Z4932 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u39 Z2032 39),Z6394,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u118 Z2782 118),(R (R Z7793 u64 64) u128 128),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4068 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5017 u12 12) u76 76),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2204,Z6604,Z2204,Z2204⟩,Z2979⟩,⟨⟨Z776,Z4215,Z776,Z776⟩,⟨(R u93 Z1590 93),Z5303,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2362 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u93 Z1082 93),(R Z4568 u107 107),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,Z6000,Z1832,Z1832⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7516,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1158 24),Z4664,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1858,Z6106,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z265,Z3794,Z265,Z265⟩,⟨Z1368,(R (R Z4968 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2083,(R (R Z6448 u64 64) u128 128),Z2083,Z2083⟩,Z2822⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4098 u12 12) u76 76) u107 107),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1493 93),(R (R (R Z5045 u12 12) u76 76) u107 107),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2282,Z6660,Z2282,Z2282⟩,Z3006⟩,⟨⟨(R u20 Z894 20),Z4364,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5575 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2435,Z7105,Z2435,Z2435⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z4727,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1924,Z6170,Z1924,Z1924⟩,⟨(R Z2676 u84 84),Z7708,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,⟨Z1396,(R (R Z4986 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2157,Z6536,Z2157,Z2157⟩,(R u118 Z2869 118)⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z4117 u12 12) u76 76),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u29 Z1509 29),Z5099,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2317 109),(R (R Z6778 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3049 u107 107)⟩,⟨⟨Z982,Z4442,Z982,Z982⟩,⟨Z1759,(R Z5741 u107 107),Z1759,Z1759⟩,⟨(R u49 Z2494 49),Z7242,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),(R (R Z4918 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1981 39),Z6270,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u118 Z2770 118),Z7748,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z343,(R (R Z4050 u12 12) u76 76),Z343,Z343⟩,⟨Z1420,(R (R Z5003 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2183,Z6580,Z2183,Z2183⟩,Z2950⟩,⟨⟨Z722,(R Z4168 u107 107),Z722,Z722⟩,⟨(R u29 Z1556 29),Z5176,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2334 45),Z6842,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z4519,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1820,Z5866,Z1820,Z1820⟩,⟨(R u113 Z2519 113),(R (R Z7382 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3384⟩⟩,⟨⟨⟨Z139,Z3733,Z139,Z139⟩,⟨Z1341,(R (R Z4936 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u39 Z2038 39),Z6408,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u118 Z2786 118),(R (R Z7802 u64 64) u128 128),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4073 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1471 29),(R (R Z5022 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2211,Z6616,Z2211,Z2211⟩,Z2986⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4232 u107 107),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1594 93),Z5453,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2381,(R (R Z6991 u64 64) u128 128),Z2381,Z2381⟩,(R Z3104 u128 128)⟩,⟨⟨(R u24 Z1096 24),Z4587,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1836,Z6016,Z1836,Z1836⟩,⟨Z2575,(R (R Z7530 u64 64) u128 128),Z2575,Z2575⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1187,(R Z4679 u107 107),Z1187,Z1187⟩,⟨Z1864,Z6126,Z1864,Z1864⟩,⟨Z2645,(R (R Z7617 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u72 Z275 72),Z3829,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1380,(R (R (R Z4973 u12 12) u76 76) u107 107),Z1380,Z1380⟩,⟨Z2107,Z6502,Z2107,Z2107⟩,Z2835⟩,⟨⟨Z512,(R (R Z4103 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1497 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6670 u64 64) u128 128),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3021⟩,⟨⟨Z929,Z4382,Z929,Z929⟩,⟨Z1730,Z5645,Z1730,Z1730⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7127 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3254⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R (R Z4904 u12 12) u76 76),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R Z1948 u54 54),Z6198,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2680 u84 84),Z7719,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z314,Z3876,Z314,Z314⟩,⟨Z1406,(R (R Z4990 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2165,Z6548,Z2165,Z2165⟩,(R u49 Z2895 49)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4123,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z5122,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2321 109),Z6800,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3054⟩,⟨⟨(R Z986 u84 84),(R Z4448 u107 107),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,Z5799,Z1765,Z1765⟩,⟨(R u113 Z2506 113),Z7262,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3706,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1311,(R (R Z4923 u12 12) u76 76),Z1311,Z1311⟩,⟨(R u39 Z1993 39),(R (R Z6292 u64 64) u128 128),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u118 Z2774 118),(R (R Z7767 u64 64) u128 128),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4054 u12 12) u76 76),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u20 Z1428 20),(R (R Z5008 u12 12) u76 76),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2187,Z6592,Z2187,Z2187⟩,Z2962⟩,⟨⟨(R Z747 u16 16),Z4183,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5182 u107 107),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2338 45),Z6850,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3086⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R Z4532 u107 107),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1824,Z5960,Z1824,Z1824⟩,⟨(R u49 Z2530 49),(R (R Z7397 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3422⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3741,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1347,(R (R Z4955 u12 12) u76 76),Z1347,Z1347⟩,⟨(R Z2056 u8 8),Z6416,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u39 Z2793 39),(R (R Z7817 u64 64) u128 128),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z466,(R (R Z4077 u12 12) u76 76),Z466,Z466⟩,⟨(R u29 Z1476 29),(R (R Z5026 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2244,(R (R Z6628 u64 64) u128 128),Z2244,Z2244⟩,Z2990⟩,⟨⟨(R u80 Z819 80),Z4251,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5464,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2385 45),(R (R Z7021 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z1127,(R Z4599 u107 107),Z1127,Z1127⟩,⟨Z1843,Z6030,Z1843,Z1843⟩,⟨(R u49 Z2587 49),Z7546,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1142 u88 88),Z4620,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1850,Z6058,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1354,(R (R Z4961 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u72 Z2071 72),Z6426,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u39 Z2803 39),(R (R Z7842 u64 64) u128 128),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z492,(R (R Z4084 u12 12) u76 76),Z492,Z492⟩,⟨(R u93 Z1486 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2253,Z6646,Z2253,Z2253⟩,Z2995⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4328,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5507,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7066,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨(R Z1197 u88 88),(R Z4691 u107 107),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1869,Z6138,Z1869,Z1869⟩,⟨Z2660,Z7691,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z284 72),Z3852,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1385,(R (R Z4978 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2136,Z6512,Z2136,Z2136⟩,Z2840⟩,⟨⟨(R Z533 u12 12),(R (R Z4109 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1502 29),(R (R Z5054 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2299 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3032⟩,⟨⟨Z934,Z4412,Z934,Z934⟩,⟨Z1749,Z5699,Z1749,Z1749⟩,⟨(R u80 Z2470 80),Z7154,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1255 29),(R (R Z4910 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u118 Z1962 118),(R (R Z6232 u64 64) u128 128),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u113 Z2719 113),Z7733,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3881,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1411,(R (R (R Z4996 u12 12) u76 76) u107 107),Z1411,Z1411⟩,⟨Z2174,(R (R Z6568 u64 64) u128 128),Z2174,Z2174⟩,(R u113 Z2928 113)⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,⟨(R u93 Z1534 93),Z5146,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),Z6812,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3066⟩,⟨⟨(R u20 Z993 20),Z4487,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1801,Z5851,Z1801,Z1801⟩,⟨(R u113 Z2512 113),(R (R Z7331 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,(R (R Z4928 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u39 Z2003 39),Z6368,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u118 Z2779 118),Z7778,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4064 u12 12) u76 76),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1452,(R (R Z5014 u12 12) u76 76),Z1452,Z1452⟩,⟨Z2198,(R (R Z6599 u64 64) u128 128),Z2198,Z2198⟩,Z2975⟩,⟨⟨(R u80 Z757 80),Z4200,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1581 93),(R Z5262 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2359 109),Z6863,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3094⟩,⟨⟨(R u93 Z1070 93),Z4556,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z5980,Z1829,Z1829⟩,⟨(R u113 Z2552 113),Z7497,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1152 24),Z4659,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1854,Z6078,Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z7591,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z255,Z3765,Z255,Z255⟩,⟨Z1358,(R (R Z4965 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u72 Z2075 72),Z6440,(R u72 Z2075 72),(R u72 Z2075 72)⟩,Z2817⟩,⟨⟨Z504,(R (R Z4095 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1490 93),(R (R (R Z5042 u12 12) u76 76) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2266 u12 12),(R (R Z6651 u64 64) u128 128),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z2999⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4343,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5541,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2412 109),Z7091,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z4718,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u109 Z1905 109),Z6154,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2668,(R (R Z7704 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u72 Z288 72),Z3861,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1393,(R (R Z4982 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2152,(R (R Z6530 u64 64) u128 128),Z2152,Z2152⟩,(R u24 Z2859 24)⟩,⟨⟨(R Z559 u76 76),(R (R Z4114 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1506 29),Z5071,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3046 u107 107)⟩,⟨⟨Z979,Z4428,Z979,Z979⟩,⟨Z1753,Z5724,Z1753,Z1753⟩,⟨(R Z2482 u128 128),Z7204,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3319⟩⟩,⟨⟨⟨Z88,Z3675,Z88,Z88⟩,⟨(R u93 Z1287 93),(R (R (R Z4915 u12 12) u76 76) u107 107),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u118 Z1969 118),Z6256,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2764 118),Z7741,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u72 Z332 72),Z3885,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u20 Z1415 20),(R (R Z5000 u12 12) u76 76),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2178,Z6572,Z2178,Z2178⟩,Z2942⟩,⟨⟨(R Z695 u16 16),Z4156,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1553,(R Z5159 u107 107),Z1553,Z1553⟩,⟨(R u45 Z2331 45),Z6839,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u20 Z997 20),Z4510,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5857 u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2516 113),(R (R Z7369 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1335,(R (R Z4933 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u39 Z2033 39),(R (R Z6398 u64 64) u128 128),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u118 Z2783 118),(R (R Z7796 u64 64) u128 128),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4070 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5018 u12 12) u76 76),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2205,Z6606,Z2205,Z2205⟩,Z2982⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4219,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1591 93),Z5307,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2363 109),(R (R Z6900 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u93 Z1083 93),Z4580,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,Z6004,Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z7520,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1161,Z4667,Z1161,Z1161⟩,⟨Z1859,Z6114,Z1859,Z1859⟩,⟨Z2626,Z7606,Z2626,Z2626⟩⟩,⟨⟨Z267,Z3799,Z267,Z267⟩,⟨Z1369,(R (R Z4969 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u45 Z2084 45),Z6494,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2828⟩,⟨⟨(R Z508 u76 76),(R (R (R Z4099 u12 12) u76 76) u107 107),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1494 93),(R (R (R Z5046 u12 12) u76 76) u107 107),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2285,Z6662,Z2285,Z2285⟩,Z3009⟩,⟨⟨Z908,Z4368,Z908,Z908⟩,⟨Z1712,Z5608,Z1712,Z1712⟩,⟨Z2446,(R (R Z7106 u64 64) u128 128),Z2446,Z2446⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u20 Z1208 20) 24),Z4728,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z1937,Z6182,Z1937,Z1937⟩,⟨(R Z2677 u84 84),(R (R Z7711 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z293,Z3873,Z293,Z293⟩,⟨Z1400,(R (R Z4987 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2158,Z6540,Z2158,Z2158⟩,Z2872⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R (R Z4118 u12 12) u76 76),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u29 Z1510 29),Z5100,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2318 109),Z6793,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3050 u107 107)⟩,⟨⟨(R Z983 u84 84),Z4443,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1761,Z5745,Z1761,Z1761⟩,⟨(R u49 Z2497 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,(R (R Z4919 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u39 Z1983 39),Z6278,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u118 Z2771 118),(R (R Z7753 u64 64) u128 128),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4051 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1422 20),(R (R Z5005 u12 12) u76 76),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2184,Z6586,Z2184,Z2184⟩,Z2958⟩,⟨⟨Z724,Z4174,Z724,Z724⟩,⟨(R u29 Z1557 29),(R Z5179 u107 107),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2335 45),(R (R Z6847 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3080⟩,⟨⟨(R u20 Z1003 20),Z4520,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1821,Z5867,Z1821,Z1821⟩,⟨(R u113 Z2521 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3735,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1344,(R (R Z4952 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2042,Z6410,Z2042,Z2042⟩,⟨Z2787,(R (R Z7807 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z455,(R (R Z4074 u12 12) u76 76),Z455,Z455⟩,⟨(R u29 Z1472 29),(R (R (R Z5023 u12 12) u76 76) u107 107),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2212,Z6622,Z2212,Z2212⟩,Z2987⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4244,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1595 93),Z5459,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2382,(R (R Z7008 u64 64) u128 128),Z2382,Z2382⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u24 Z1098 24),Z4588,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1837,Z6024,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z7533,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3596,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1191,(R Z4683 u107 107),Z1191,Z1191⟩,⟨Z1865,Z6128,Z1865,Z1865⟩,⟨(R u20 Z2646 20),(R (R Z7622 u64 64) u128 128),(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨(R u72 Z276 72),Z3830,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1381,(R (R Z4974 u12 12) u76 76),Z1381,Z1381⟩,⟨(R u109 Z2115 109),Z6504,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2836 u103 103)⟩,⟨⟨Z524,(R (R Z4104 u12 12) u76 76),Z524,Z524⟩,⟨(R u93 Z1498 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z6672 u64 64) u128 128),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3023⟩,⟨⟨(R Z930 u84 84),Z4386,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1734,Z5668,Z1734,Z1734⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7136 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1216 24),(R (R Z4906 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u118 Z1953 118),Z6210,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R Z2705 u54 54),(R (R Z7722 u64 64) u128 128),(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R u39 Z315 39),Z3877,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1407,(R (R Z4991 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2166,Z6554,Z2166,Z2166⟩,(R u49 Z2907 49)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4124,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),Z5127,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3055⟩,⟨⟨Z988,Z4460,Z988,Z988⟩,⟨(R u39 Z1770 39),(R Z5839 u107 107),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2507 113),Z7268,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1317,(R (R Z4924 u12 12) u76 76),Z1317,Z1317⟩,⟨(R u39 Z1996 39),Z6350,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u118 Z2775 118),Z7769,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4055 u12 12) u76 76),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u20 Z1431 20),(R (R Z5009 u12 12) u76 76),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2188,Z6594,Z2188,Z2188⟩,Z2965⟩,⟨⟨(R Z748 u16 16),Z4184,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z5183,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2339 45),(R (R Z6855 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3087⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z4540,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1825,Z5968,Z1825,Z1825⟩,⟨(R u49 Z2532 49),Z7490,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1348,(R (R Z4956 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2067,Z6418,Z2067,Z2067⟩,⟨(R u39 Z2795 39),(R (R Z7822 u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z476,(R (R Z4078 u12 12) u76 76),Z476,Z476⟩,⟨(R u29 Z1477 29),(R (R Z5027 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2245,Z6630,Z2245,Z2245⟩,Z2991⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4252,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u80 Z1638 80),Z5469,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2386 45),Z7045,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u118 Z1128 118),Z4604,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1846,Z6032,Z1846,Z1846⟩,⟨(R u49 Z2589 49),Z7549,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35525 ok35525)
