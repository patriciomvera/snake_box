import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s34834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 7674737355146901635140) (lf 57349)) (node (lf 6641602578041397330052) (lf 963886874261880899) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664485213765386246) (lf 8855401021365870575662) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132506789159081) (lf 9395699724) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 109960827043856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 116561118134336) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 107762072190996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 96217938911371) (lf 819744752982736926) (lf 96217938911371) (lf 96217938911371)) (node (lf 99517816152213) (lf 1117009266424315934) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510256201) (lf 882790748243132424) (lf 6510256201) (lf 6510256201)) (node (lf 136905775538391) (lf 7231871364596804927524) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10671546503) (lf 864791194952532022) (lf 10671546503) (lf 10671546503)) (node (lf 4094074925) (lf 100067101294636) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 8707529810309797806088) (lf 7852597349) (lf 7852597349)) (node (lf 141304224751857) (lf 9002947947960004640806) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1204363) (lf 3457327) (lf 8781587036667273412678) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1080987066810892384) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416071) (lf 8265042163909842763828) (lf 5436416071) (lf 5436416071)) (node (lf 1071986469458493610) (lf 1153049057351761932) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 92918464454789) (lf 3178861) (lf 92918464454789) (lf 92918464454789)) (node (lf 846771849111306380) (lf 8855446040869469945872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 9298167925027583557696) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 1153030366190682132) (lf 7986913395) (lf 7986913395))) (node (node (lf 1225023080250834952) (lf 900812295390167080) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424767508519) (lf 8264925063722461151272) (lf 65424767508519) (lf 65424767508519)) (node (lf 120960373571738) (lf 85222083723284) (lf 120960373571738) (lf 120960373571738)) (node (lf 141303956300021) (lf 17181212708) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1269907) (lf 12886237248) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 116559775957036) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 107761266884616) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 2097208) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 1153056760107286632) (lf 4630814725)) (node (lf 22542605918217) (lf 8855193839290336739344) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 1117015864970575924) (lf 128107132035271) (lf 128107132035271)) (node (lf 9298240007368016167084) (lf 7674593210272011567118) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 6715398556030482104350) (lf 131403384971407) (lf 131403384971407)) (node (lf 117112149942421) (lf 1117024662405906504) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781798452) (lf 91269531746326) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161191059) (lf 1008900880973791267) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 1117002670025539624) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321745) (lf 13959913552) (lf 6510321745) (lf 6510321745)) (node (lf 14020088513050675216444) (lf 1153030367264423972) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1581215) (lf 13422362659) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702584) (lf 9298167914032467279916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 8707745983091911983112) (lf 16577798375) (lf 16577798375)) (node (lf 3162383) (lf 130855843250256) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 127554691580068) (lf 9297942718657935556624) (lf 127554691580068) (lf 127554691580068)) (node (lf 15772246155) (lf 8855392018564662329398) (lf 15772246155) (lf 15772246155)) (node (lf 16175194287) (lf 675621311724306452) (lf 16175194287) (lf 16175194287))) (node (node (lf 94567463469188) (lf 900799095143686160) (lf 94567463469188) (lf 94567463469188)) (node (lf 16308953267) (lf 1116992773749653534) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003799) (lf 8855401042256591503444) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 936831191234314262) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295670933) (lf 1008913530592428078) (lf 14295670933) (lf 14295670933)) (node (lf 1564861) (lf 6715398563727063498796) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 140750642962500) (lf 1925349) (lf 1925349)) (node (lf 16577847487) (lf 891803990382542886) (lf 16577847487) (lf 16577847487))) (node (node (lf 29140078370853) (lf 15033172003) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953868501719538221060) (lf 8265006131814288850990) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282160193960348811304) (lf 1153056753664835592) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3391773) (lf 936856480001851448) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548871) (lf 3326247) (lf 1153030369411907652) (lf 548871)) (node (lf 8412526040113556504708) (lf 1080980471888609364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 1117015864567922734) (lf 14430052551) (lf 14430052551)) (node (lf 8855486620552901755048) (lf 129751768203276) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 40133315338247) (lf 3490145) (lf 40133315338247) (lf 40133315338247)) (node (lf 59926403915789) (lf 116557896908816) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192721) (lf 16644571200) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363537) (lf 129752305074196) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671480967) (lf 10603749406) (lf 10671480967) (lf 10671480967)) (node (lf 134702859460757) (lf 8855446048566051340318) (lf 134702859460757) (lf 134702859460757)) (node (lf 189122443133000) (lf 1071931486360158216) (lf 189122443133000) (lf 189122443133000)) (node (lf 16712130743) (lf 9002758795676143108132) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 954863187500105782) (lf 14429642887) (lf 14429642887)) (node (lf 8389107757) (lf 9297978762848117375020) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 90169080578056) (lf 7315693637) (lf 7315693637)) (node (lf 141304224686273) (lf 8781695105466144456742) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1597587) (lf 3359031) (lf 1153051260267364422) (lf 1597587)) (node (lf 100616656707719) (lf 1135030262339436640) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436416069) (lf 116560312827956) (lf 5436416069) (lf 5436416069)) (node (lf 68727060930661) (lf 6124994650483552600078) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 110512261111941) (lf 3285391) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707709974640019669132) (lf 9298239956233342550032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309199059) (lf 117661166649416) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 8707908119275567382548) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 963877533915988008) (lf 114908697059465) (lf 114908697059465)) (node (lf 93694038668630720082395158) (lf 8264952085320225423400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794717) (lf 140748495216676) (lf 794717) (lf 794717)) (node (lf 1153058410315284712) (lf 1062939679261130788) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 156136825651212) (lf 954868679756505152) (lf 156136825651212) (lf 156136825651212)) (node (lf 12953575607) (lf 16644407340) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 129751499767816) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 129755526299716) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 6641602564839673528336) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 8265006136212335362102) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135039063399366828) (lf 108861181181966) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1140957195) (lf 3441021) (lf 1140957195) (lf 1140957195)) (node (lf 1071961176664260774) (lf 8264925058224903012382) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364932) (lf 16644735060) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028083) (lf 8560036930209727168534) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 136350984929315) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 123156577386536) (lf 35737953558581) (lf 35737953558581)) (node (lf 17248821469) (lf 16375832692) (lf 17248821469) (lf 17248821469)) (node (lf 141304224719037) (lf 1153051257985663012) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1843393) (lf 954873085252239432) (lf 1843393) (lf 1843393)) (node (lf 17248559295) (lf 6715425586424339398702) (lf 17248559295) (lf 17248559295)) (node (lf 16040911047) (lf 1153030365385375752) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 129757942218856) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617434119) (lf 3293515) (lf 2617434119) (lf 2617434119)) (node (lf 127554691563656) (lf 8855247882485865283600) (lf 127554691563656) (lf 127554691563656)) (node (lf 16040730823) (lf 9298122883533751631926) (lf 16040730823) (lf 16040730823)) (node (lf 1958119) (lf 90169885884436) (lf 1958119) (lf 1958119))) (node (node (lf 25840603750411) (lf 13087408144) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638579237) (lf 1116998271307874334) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 9298167936022699835476) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513108) (lf 1107967979624529942) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 30238650327059) (lf 819754099167117364) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 8264925065921484406828) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 140750777180230) (lf 1925351) (lf 1925351)) (node (lf 17181819070) (lf 1098969576328593446) (lf 17181819070) (lf 17181819070))) (node (node (lf 88255274378863047984037892) (lf 16107044899) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 7896107279136445759534) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404841) (lf 7674512144379207122956) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522845) (lf 1062958370958917688) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 9076734940747651481668) (lf 1138821)) (node (lf 30239321546759) (lf 1135023662652096579) (lf 30239321546759) (lf 30239321546759)) (node (lf 118210990497927) (lf 7379517383576880857140) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 936825693676175372) (lf 1925227) (lf 1925227))) (node (node (lf 79791760605864921497911300) (lf 3195235) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532865973856059404) (lf 16644177936) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027399313) (lf 1117009268706017344) (lf 14027399313) (lf 14027399313)) (node (lf 141303419314385) (lf 936830091722686484) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1187857) (lf 963877533244899358) (lf 1187857) (lf 1187857)) (node (lf 1098981675319574676) (lf 1135043456143425566) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1007711) (lf 9396248588) (lf 1007711) (lf 1007711)) (node (lf 16577880279) (lf 107763145932836) (lf 16577880279) (lf 16577880279))) (node (node (lf 118208171532423) (lf 1008906378532012067) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980123837) (lf 7896071249239915102252) (lf 16980123837) (lf 16980123837)) (node (lf 6778560549) (lf 1153011673687425032) (lf 6778560549) (lf 6778560549)) (node (lf 9482761497348356702400) (lf 13153894456) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1409359877) (lf 3211577) (lf 9003056057440805912656) (lf 1409359877)) (node (lf 127005338427527) (lf 6641539514444890226704) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259970569) (lf 16644472884) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091627) (lf 90169483231246) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490266249) (lf 3195253) (lf 13490266249) (lf 13490266249)) (node (lf 61026049777679) (lf 8264898036627138740254) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 138551887888456) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 90170020102166) (lf 16577880243) (lf 16577880243))) (node (node (lf 14026940553) (lf 1080956280485314600) (lf 14026940553) (lf 14026940553)) (node (lf 93696104730989123407757334) (lf 8264961092519480180776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305045) (lf 882796796832153638) (lf 15101305045) (lf 15101305045)) (node (lf 140754200477928) (lf 7305793448880598712356) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1288063580368977934) (lf 1008911880586788928) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819292319) (lf 1117009267363840044) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 891787497708126216) (lf 7047274535) (lf 7047274535)) (node (lf 3490055) (lf 127556637229126) (lf 3490055) (lf 3490055)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 8264916043329066860560) (lf 57728185999369) (lf 57728185999369)) (node (lf 936859236700815496) (lf 8855337975369133785142) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194347) (lf 17181032462) (lf 16175194347) (lf 16175194347))) (node (node (lf 3020005381) (lf 3383707) (lf 3020005381) (lf 3020005381)) (node (lf 8781505959233624260750) (lf 98966650126366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 16644751446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 108861718052886) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5704425477) (lf 819750793317302307) (lf 5704425477) (lf 5704425477)) (node (lf 1405154423445291048) (lf 8855392010868080934952) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 942181) (lf 107762541953080) (lf 942181) (lf 942181)) (node (lf 1153060609204256988) (lf 107763280150566) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 319523) (lf 1135017070347386952) (lf 319523) (lf 319523)) (node (lf 581699) (lf 9297969756748374245422) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 9076734907762302648328) (lf 15503777959) (lf 15503777959)) (node (lf 3195157) (lf 130857722298476) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597689991) (lf 3211609) (lf 9597689991) (lf 9597689991)) (node (lf 7181033515) (lf 100065222246416) (lf 7181033515) (lf 7181033515)) (node (lf 13624729743) (lf 1117024661197946934) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946281) (lf 8560027921910960783380) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9961448974183116652550) (lf 1008895936393117712) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64324987412517) (lf 9298059819944828796958) (lf 64324987412517) (lf 64324987412517)) (node (lf 135254360342726) (lf 8855446079352376918102) (lf 135254360342726) (lf 135254360342726)) (node (lf 9298262528114529304756) (lf 8560181045397803286550) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47832447049751) (lf 12080144436) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 7084360466799689891884) (lf 1466523) (lf 1466523)) (node (lf 1990891) (lf 140753998143606) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 8560172046994641551398) (lf 17249050849) (lf 17249050849))) (node (node (lf 95119098552453) (lf 2031779) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276696404162) (lf 123156980039726) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136905372803301) (lf 90169349013516) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473695) (lf 1044949469739221048) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 1153051260133146692) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 136353803845667) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 8265006135112823734324) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 9002947933666353479692) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731907719) (lf 3211625) (lf 9731907719) (lf 9731907719)) (node (lf 130303739125901) (lf 9298113855443775946768) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353737) (lf 1117010368217661504) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011731837136) (lf 7674728321559367811092) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 44531361882121) (lf 136352529367070) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 9297933724652820332584) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 85221681070094) (lf 1810587) (lf 1810587)) (node (lf 16577781943) (lf 129753378816036) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237129) (lf 136351656992822) (lf 1237129) (lf 1237129)) (node (lf 1135012671898681516) (lf 109962706092076) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15638241445) (lf 8707610875103090622472) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 15838576696) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 1153056758496673872) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 1116979578670399504) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028745) (lf 1117009267900710964) (lf 7047028745) (lf 7047028745)) (node (lf 132507057823917) (lf 8560027918612425900046) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 94568603549726) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5704818709) (lf 8855401035659521736776) (lf 5704818709) (lf 5704818709)) (node (lf 68727329415221) (lf 8560027923010472411158) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3422724115) (lf 11543085091) (lf 3422724115) (lf 3422724115)) (node (lf 105015642742935) (lf 1116998271978962984) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338135) (lf 1269816) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 1153029267752779812) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777367054) (lf 136352328081472) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564831) (lf 1117010366875484204) (lf 1564831) (lf 1564831)) (node (lf 7986798663) (lf 140746615619592) (lf 7986798663) (lf 7986798663)) (node (lf 3260681) (lf 135253218738246) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 6715398548333900709904) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 117659958689846) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 8707908115977032499214) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 878297594512916496) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282405043) (lf 9297969747952281223198) (lf 12282405043) (lf 12282405043)) (node (lf 6376054807) (lf 138553498501216) (lf 6376054807) (lf 6376054807)) (node (lf 139104933028021) (lf 130851950936086) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295408787) (lf 13087653934) (lf 14295408787) (lf 14295408787)) (node (lf 516147) (lf 1117015864165269544) (lf 516147) (lf 516147)) (node (lf 942187) (lf 891820488761327684) (lf 942187) (lf 942187)) (node (lf 1139544861982818492) (lf 129753513033766) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1368227) (lf 14228676692) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 8264961095818015064110) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040712) (lf 1153049057083326472) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277079) (lf 17181818990) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 9297978747454954586128) (lf 15772000427) (lf 15772000427)) (node (lf 114362766901390) (lf 7822320312737077985344) (lf 114362766901390) (lf 114362766901390)) (node (lf 1657386792662171752) (lf 7231871355800711905300) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 96216999387271) (lf 1135014318145765392) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864341) (lf 131951999451166) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108003719927611542) (lf 9298240000213807661152) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 65427854778423) (lf 1153035863883120662) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10256777044238822162438) (lf 1008905283517022260) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 7896017206044386557996) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 78074452492296) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 8560181054193896308774) (lf 17249018049) (lf 17249018049))) (node (node (lf 99517413499013) (lf 16912769148) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276495052932) (lf 8265096203806836424750) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835899561) (lf 9076536751577721241612) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195173) (lf 140753058463800) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 8560181070686570725444) (lf 155653)) (node (lf 8412526040113757855906) (lf 963886881576763476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736542807803314182) (lf 1117010367009701934) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835670185) (lf 107761535320076) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 7896107262643771342864) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 117660629778496) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363565) (lf 108861583835156) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671480971) (lf 864780749256523806) (lf 10671480971) (lf 10671480971)) (node (lf 134702322573477) (lf 9298113863140357341214) (lf 134702322573477) (lf 134702322573477)) (node (lf 1549291054145634376) (lf 891797947497889800) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905775538359) (lf 7305658340891777351716) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12282224791) (lf 900819991971561526) (lf 12282224791) (lf 12282224791)) (node (lf 499765) (lf 7822239236948668891180) (lf 499765) (lf 499765)) (node (lf 7047258181) (lf 1153002877594271752) (lf 7047258181) (lf 7047258181)) (node (lf 141304224751841) (lf 9076734924254977064998) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1335435) (lf 3506479) (lf 1153035867104346182) (lf 1335435)) (node (lf 100617059377319) (lf 1080987068958376032) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047028807) (lf 8855337974269622157364) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 6051198666989325418510) (lf 1941613) (lf 1941613))) (node (node (lf 110510650499205) (lf 3244397) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062952877763674276) (lf 1117015862554656784) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7718232147) (lf 1117024661869035584) (lf 7718232147) (lf 7718232147)) (node (lf 7852679219) (lf 8560226080294565445652) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724190736521) (lf 11275624488) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508503) (lf 1116988376374165544) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 10403102742) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 882795691481956388) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269899) (lf 12885450816) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 117659287601196) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 108860778528776) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 108864805060676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 1153055660864077932) (lf 9463472261)) (node (lf 57727112241189) (lf 1116985076228620304) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 9298167918430513791028) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080994218402152620) (lf 1153012773601722382) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 95668115193886) (lf 105015105872015) (lf 105015105872015)) (node (lf 134705007206597) (lf 1135043458961997896) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936101522781667380) (lf 747680005273993238) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 12013723795) (lf 1008900885470511148) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 9298059825442386935848) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1585320401457348688) (lf 15570526312) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050138345532) (lf 8707908128071660404772) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1843359) (lf 13422362691) (lf 1843359) (lf 1843359)) (node (lf 175926223028284) (lf 1117024660526858284) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257863) (lf 1153029265873731592) (lf 15638257863) (lf 15638257863)) (node (lf 3211535) (lf 134154378182736) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543626759) (lf 3342663) (lf 1543626759) (lf 1543626759)) (node (lf 1044928033423917192) (lf 6715425569931664982032) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027415751) (lf 1117009268034928694) (lf 14027415751) (lf 14027415751)) (node (lf 1958123) (lf 7231799298206673846292) (lf 1958123) (lf 1958123))) (node (node (lf 94567664820356) (lf 9663963152) (lf 94567664820356) (lf 94567664820356)) (node (lf 16308920467) (lf 105563719991326) (lf 16308920467) (lf 16308920467)) (node (lf 65427317907479) (lf 9298122900026426048596) (lf 65427317907479) (lf 65427317907479)) (node (lf 139104664461493) (lf 1044917583901818902) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283269) (lf 1135002771930857507) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548467) (lf 95669054717996) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 140750642700356) (lf 1990885) (lf 1990885)) (node (lf 17181884654) (lf 936839987327336486) (lf 17181884654) (lf 17181884654))) (node (node (lf 24741763391493) (lf 15033720928) (lf 24741763391493) (lf 24741763391493)) (node (lf 11953940559313576148996) (lf 1116998272381616174) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960214593576) (lf 78074720927756) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3440925) (lf 140750642249784) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548883) (lf 3457321) (lf 8560226106682844512324) (lf 548883)) (node (lf 1368103) (lf 136353670258772) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 9298167915131978907694) (lf 15503794375) (lf 15503794375)) (node (lf 9150634525732254580904) (lf 130851279847436) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 40134926016521) (lf 3514795) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068316684945203691532) (lf 117657408552976) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1513271052884049936) (lf 138551351017536) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 141303419347177) (lf 134150351650836) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222791) (lf 954852741804097566) (lf 11745222791) (lf 11745222791)) (node (lf 134702322458773) (lf 1117015863494180894) (lf 134702322458773) (lf 134702322458773)) (node (lf 189122443116616) (lf 140747891343368) (lf 189122443116616) (lf 189122443116616)) (node (lf 136905775440087) (lf 9076545771971115532324) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14429905047) (lf 954870335600754742) (lf 14429905047) (lf 14429905047)) (node (lf 1024061) (lf 7379562415175108132908) (lf 1024061) (lf 1024061)) (node (lf 7315693605) (lf 7231862342004387381256) (lf 7315693605) (lf 7315693605)) (node (lf 141303956250849) (lf 1153049059096592422) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 1153055658313941062) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 1135030264486920288) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 117659824472116) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930605) (lf 82472901722126) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11342585993) (lf 3457393) (lf 11342585993) (lf 11342585993)) (node (lf 1062952877763625100) (lf 1135043455203901456) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 123158724870216) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 1153049057888632852) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940489) (lf 1008898686447255592) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855654) (lf 1116991674909098024) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369941) (lf 11141341222) (lf 8389369941) (lf 8389369941)) (node (lf 1153058410315284712) (lf 1098968476816965668) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 138550008840236) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 134149546344456) (lf 7449944167) (lf 7449944167)) (node (lf 3514795) (lf 134153572876356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 7084324422609508073488) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 1116998272918487094) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 114358739402766) (lf 1957999) (lf 1957999))) (node (node (lf 3020005387) (lf 3473789) (lf 3020005387) (lf 3020005387)) (node (lf 1071952929991475342) (lf 1116988375703076894) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990909030104334484) (lf 138552693194836) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641320661) (lf 8707610882799672016918) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3556941843) (lf 136350985904172) (lf 3556941843) (lf 3556941843)) (node (lf 31339772813353) (lf 131952670539816) (lf 31339772813353) (lf 31339772813353)) (node (lf 17248821457) (lf 16510050422) (lf 17248821457) (lf 17248821457)) (node (lf 141304224653533) (lf 1153052357497307172) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123158188507280) (lf 963880284506996808) (lf 123158188507280) (lf 123158188507280)) (node (lf 17248559293) (lf 98967723868206) (lf 17248559293) (lf 17248559293)) (node (lf 16040911015) (lf 8560226073697495678984) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 130857453863016) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764917767) (lf 3178833) (lf 4764917767) (lf 4764917767)) (node (lf 1400875) (lf 1116991673298485264) (lf 1400875) (lf 1400875)) (node (lf 14027382927) (lf 8855446061760190873654) (lf 14027382927) (lf 14027382927)) (node (lf 16040911023) (lf 738671706507608084) (lf 16040911023) (lf 16040911023))) (node (node (lf 25840603750407) (lf 954842291477438480) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638579221) (lf 9298023791147809767454) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 1117024663211212884) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513076) (lf 140747555143702) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 47830836371475) (lf 864790095440904244) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564843) (lf 8855220876281263800364) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 140750776918086) (lf 1990887) (lf 1990887)) (node (lf 16510730430) (lf 140748628885542) (lf 16510730430) (lf 16510730430))) (node (node (lf 88255274414891845003001860) (lf 16107044931) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111478853765) (lf 8265042160611307880494) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915977) (lf 6051207673089068548108) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359007) (lf 1098987168514752568) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 1153035866970128452) (lf 1204357)) (node (lf 30239724199943) (lf 1135023667417153620) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503909063) (lf 8264961099116549947444) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 140746884055052) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205152082650513412) (lf 3309923) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11068532865973856010252) (lf 138548129792016) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16175079633) (lf 9298113881832055013440) (lf 16175079633) (lf 16175079633)) (node (lf 9445818464107210014928) (lf 1044916484390191124) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9346855575561) (lf 1008895937332641822) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098977826827436180) (lf 94569274638376) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696389844770111562) (lf 85221546852364) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16577880247) (lf 108862657576996) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026205551422750854) (lf 1008906383028650038) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 8265006130714777223212) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 91268592222216) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 13288128568) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 1153049061915164752) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 7084261372214724771856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047094345) (lf 138550545711156) (lf 7047094345) (lf 7047094345)) (node (lf 132507057873069) (lf 738668407972724750) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7379454313395251101828) (lf 3277173) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11142112669538808283150) (lf 1116985077168144414) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8929188018558074372242) (lf 7896161336625625464904) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 738672806019235862) (lf 16309182643) (lf 16309182643))) (node (node (lf 936828446616682632) (lf 1134999476013858856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 100617327796375) (lf 8855256902879259574312) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 891803996086911014) (lf 16980386013) (lf 16980386013)) (node (lf 140754200461544) (lf 8560172045895129923620) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1288081172555022350) (lf 1008913531800387648) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1564855) (lf 9298113870836938735660) (lf 1564855) (lf 1564855)) (node (lf 7986864231) (lf 936823494652919816) (lf 7986864231) (lf 7986864231)) (node (lf 3178761) (lf 129755660517446) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786378440740) (lf 1116987275251908624) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1044945627757707400) (lf 1117002670965063734) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194347) (lf 140747018272782) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652990688889487364) (lf 94568939282476) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 8264952079822667284510) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 138552827412566) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 134706483601589) (lf 114359276273686) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5704687637) (lf 819750800632234030) (lf 5704687637) (lf 5704687637)) (node (lf 1405158271937331240) (lf 1117009267095404584) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 827427) (lf 108862053597240) (lf 827427) (lf 827427)) (node (lf 1153060609204256956) (lf 108862791794726) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 352291) (lf 14227767331) (lf 352291) (lf 352291)) (node (lf 614467) (lf 7379517380278345973806) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 1153035862943596552) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 134156257230956) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 7896026197850478526480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040681615) (lf 9298239977124063477814) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946257) (lf 9076536755975767752724) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9961448981879698046982) (lf 136350381768720) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64324987412501) (lf 116558836432926) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211594469526) (lf 9298167937122211463254) (lf 118211594469526) (lf 118211594469526)) (node (lf 9298276040562678857908) (lf 8707754997987748134934) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 47832446984199) (lf 954862087988478004) (lf 47832446984199) (lf 47832446984199)) (node (lf 1400987) (lf 7379508371979579588652) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 76974940848136) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 9002893904764476096550) (lf 17249050817) (lf 17249050817))) (node (node (lf 125905692598437) (lf 2031683) (lf 125905692598437) (lf 125905692598437)) (node (lf 954873085387358340) (lf 131953073193006) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789388489) (lf 738667308461096972) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490079) (lf 1062963868517138488) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 1153055658179723332) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 136353804738646) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4899528773) (lf 1116998272784269364) (lf 4899528773) (lf 4899528773)) (node (lf 15906726059) (lf 9076734909961325903884) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342520455) (lf 3260777) (lf 11342520455) (lf 11342520455)) (node (lf 103915460010125) (lf 8855401004873196158992) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085524113) (lf 9298122889031309770816) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153054011731804368) (lf 1153029266679037972) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1224988445433233416) (lf 1134996726899245086) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 7379481348182792060968) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728715) (lf 747682760227078164) (lf 1728715) (lf 1728715)) (node (lf 16577650871) (lf 130852890460196) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220745) (lf 1135007172595253302) (lf 1220745) (lf 1220745)) (node (lf 1564735) (lf 8855337969871575646252) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 9002758780282980319240) (lf 16443613413) (lf 16443613413)) (node (lf 3227907) (lf 15972810808) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 8781713156148537688168) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 6641584550441164013584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 8265105214304626065460) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104396091565) (lf 9076536752677232869390) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722763) (lf 3342711) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 7822194193255813709854) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852433429) (lf 1117010368754532424) (lf 7852433429) (lf 7852433429)) (node (lf 68727329300533) (lf 8707601875600417259542) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3422740499) (lf 11544059948) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322663) (lf 109962437656616) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338079) (lf 1007672) (lf 6510338079) (lf 6510338079)) (node (lf 68727329366109) (lf 8560181053094384680996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10671546511) (lf 136352327295040) (lf 10671546511) (lf 10671546511)) (node (lf 1581121) (lf 9298122878036193493036) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 7305793433487435923464) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 17181491270) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 95667175669776) (lf 128104447402121) (lf 128104447402121)) (node (lf 1486246156182241290) (lf 123157516910646) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 132507192058031) (lf 1153056754067488782) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 79174300680324) (lf 810737552788455440) (lf 79174300680324) (lf 79174300680324)) (node (lf 12148170899) (lf 100066161770526) (lf 12148170899) (lf 12148170899)) (node (lf 7986667591) (lf 16644964464) (lf 7986667591) (lf 7986667591)) (node (lf 136905641205973) (lf 135249997512726) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117110136283283) (lf 954858784151683107) (lf 117110136283283) (lf 117110136283283)) (node (lf 516139) (lf 9298167911833444024360) (lf 516139) (lf 516139)) (node (lf 942147) (lf 891820486613844036) (lf 942147) (lf 942147)) (node (lf 17249001711) (lf 135251071254566) (lf 17249001711) (lf 17249001711))) (node (node (lf 1400995) (lf 14362001443) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 1116992774823395374) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040680) (lf 9003074032256896827400) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293463) (lf 17181868148) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 105562780467216) (lf 11745452171) (lf 11745452171)) (node (lf 130855844003982) (lf 8265042170506912530496) (lf 130855844003982) (lf 130855844003982)) (node (lf 13577312605488510992464) (lf 7305658332095684329492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956871) (lf 756694358199435294) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 16644292638) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510272597) (lf 1135043460572610656) (lf 6510272597) (lf 6510272597)) (node (lf 1684411689229664342) (lf 8707908120375079010326) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 10671546515) (lf 1008913530995081268) (lf 10671546515) (lf 10671546515)) (node (lf 4362575917) (lf 8264952087519248678956) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 6051198663690790535176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952545) (lf 1153030367398641702) (lf 17248952545) (lf 17248952545))) (node (node (lf 125906229502117) (lf 16912449603) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 8855392014166615818286) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 1153011673955860492) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260709) (lf 140753326932024) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155655) (lf 3260711) (lf 9002902928456405270596) (lf 155655)) (node (lf 8412490009117514285188) (lf 1008922877850550356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 9298122879135705120814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 114358605185036) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1117002668414926864) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 123158187999296) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363561) (lf 114359142055956) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11745222795) (lf 900809546275553310) (lf 11745222795) (lf 11745222795)) (node (lf 103915996881045) (lf 8855401012569777553438) (lf 103915996881045) (lf 103915996881045)) (node (lf 189122443133012) (lf 936833943771676680) (lf 189122443133012) (lf 189122443133012)) (node (lf 16712130791) (lf 8560036937906308562980) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429708439) (lf 12215148598) (lf 14429708439) (lf 14429708439)) (node (lf 8389107765) (lf 8264961094718503436332) (lf 8389107765) (lf 8389107765)) (node (lf 7047258149) (lf 7674521149379438624776) (lf 7047258149) (lf 7047258149)) (node (lf 141304224751809) (lf 1153035864956862502) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1597579) (lf 3277107) (lf 9003056051943247773766) (lf 1597579)) (node (lf 96218610196615) (lf 136354475565152) (lf 96218610196615) (lf 96218610196615)) (node (lf 4899528713) (lf 1117002670830846004) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930667) (lf 81373390077966) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11342520453) (lf 3260781) (lf 11342520453) (lf 11342520453)) (node (lf 1062944631225090188) (lf 9298167898639304491024) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839151123) (lf 1135043458425126976) (lf 5839151123) (lf 5839151123)) (node (lf 7718199347) (lf 9002947938064399990804) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956877) (lf 954855490918711336) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 7379508369780556333096) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321749) (lf 85222217941014) (lf 6510321749) (lf 6510321749)) (node (lf 141303956300009) (lf 891802890870915108) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 156134677839884) (lf 13087801408) (lf 156134677839884) (lf 156134677839884)) (node (lf 4228309023) (lf 123156845821996) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 114358336749576) (lf 15369543845) (lf 15369543845)) (node (lf 3326211) (lf 114362363281476) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 1153056760509939822) (lf 10000343173)) (node (lf 31338833174537) (lf 9297915697060171284496) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 1117024661063729204) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135039063399415980) (lf 9529917454) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 7822203200455068467230) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 123159530176596) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 7305658333195195957270) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161207443) (lf 1008900880973979692) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 116559507521576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 141302345474257) (lf 15838961772) (lf 141302345474257) (lf 141302345474257)) (node (lf 114852565098911132447113276) (lf 9076843009546522525732) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1581201) (lf 13423370312) (lf 1581201) (lf 1581201)) (node (lf 175926223028280) (lf 9298239971626505338924) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638257831) (lf 7674737322161552801800) (lf 15638257831) (lf 15638257831)) (node (lf 3244303) (lf 135253889826896) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 2617368583) (lf 2617368583)) (node (lf 1044928033423917192) (lf 7084360451406527102992) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040730827) (lf 8265105215404137693238) (lf 16040730827) (lf 16040730827)) (node (lf 16040943791) (lf 7674521155976508391444) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 8265006123018195828766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 8855446078252865290324) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 1062931982679736342) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087049461892) (lf 1135002774548742190) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548459) (lf 7822203208151649861676) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 936857584546742342) (lf 1876163) (lf 1876163)) (node (lf 140753999085758) (lf 1044926379994841126) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 29139809902597) (lf 15033172035) (lf 29139809902597) (lf 29139809902597)) (node (lf 97926681115941660810297348) (lf 9298023799943902789678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803303) (lf 6051198665889813790732) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473693) (lf 936857579513495608) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 8707800059272789360708) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 136353669611587) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512007) (lf 1117024660661076014) (lf 13490512007) (lf 13490512007)) (node (lf 9150666052579047833768) (lf 134149814779916) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9740061023700435124228) (lf 3539297) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532865973856059428) (lf 123154966773776) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101206729) (lf 8265096213702441074752) (lf 15101206729) (lf 15101206729)) (node (lf 132507057856721) (lf 17181081620) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11745353871) (lf 954870333990141982) (lf 11745353871) (lf 11745353871)) (node (lf 846776247694688404) (lf 9298167906335885885470) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 778333) (lf 738675560435449868) (lf 778333) (lf 778333)) (node (lf 136905775440055) (lf 1153012775078117412) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118208171532435) (lf 963870386754863158) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559221) (lf 105564659515436) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 8707601867903835865096) (lf 7852564549) (lf 7852564549)) (node (lf 141303956250817) (lf 1153051258119880742) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1153056757825585222) (lf 1089541)) (node (lf 100617059360903) (lf 138555109433468) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028805) (lf 123157382692916) (lf 7047028805) (lf 7047028805)) (node (lf 13429734148749317144620) (lf 1153003977508569102) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13490069641) (lf 3482023) (lf 13490069641) (lf 13490069641)) (node (lf 1433647) (lf 7379454321087469649950) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 131954818023496) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 1153055654958497812) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697043081) (lf 1008898681950724136) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855638) (lf 7379517376979811090472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761941) (lf 11141079078) (lf 761941) (lf 761941)) (node (lf 140754200477940) (lf 1107975676205924388) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 34636696838159) (lf 963875884313002048) (lf 34636696838159) (lf 34636696838159)) (node (lf 1581247) (lf 8265096202707324796972) (lf 1581247) (lf 1581247)) (node (lf 7986815079) (lf 17180983304) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 17181474884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 94567664025616) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035209) (lf 109963377180726) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856897071) (lf 127552879132686) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1140957189) (lf 3506557) (lf 1140957189) (lf 1140957189)) (node (lf 1071961176664260750) (lf 6715425577628246376478) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364884) (lf 123159664394326) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641320629) (lf 10066788374) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5704425491) (lf 1135001672419213347) (lf 5704425491) (lf 5704425491)) (node (lf 35737953558569) (lf 16644374568) (lf 35737953558569) (lf 35737953558569)) (node (lf 140752589652176) (lf 16509788278) (lf 140752589652176) (lf 140752589652176)) (node (lf 141304224653501) (lf 1153055656032239652) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1335331) (lf 136352864206883) (lf 1335331) (lf 1335331)) (node (lf 140750441922748) (lf 8264952088618760306734) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 8707800026287440527368) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 134155988795496) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 4765048839) (lf 4765048839)) (node (lf 3154485291) (lf 9297969740255699828752) (lf 3154485291) (lf 3154485291)) (node (lf 16040730767) (lf 1117015865104793654) (lf 16040730767) (lf 16040730767)) (node (lf 1958063) (lf 7231862348601457147924) (lf 1958063) (lf 1958063))) (node (node (lf 81604190059559036492267526) (lf 954870333050617872) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864371) (lf 109961766567966) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164759) (lf 9298239993616737894484) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040563618382004) (lf 1153029266813255702) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 30238650327047) (lf 900818892459933748) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564827) (lf 1116988376642601004) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 1044949473161969744) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 7305793449980110340134) (lf 17249050873) (lf 17249050873))) (node (node (lf 88255274414894044026257412) (lf 16107724912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907571875973) (lf 116559910174766) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835915945) (lf 82472767504396) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408159) (lf 1107994367903711288) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 9003056050843736145988) (lf 1335429)) (node (lf 56628540203047) (lf 1008923977362178134) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430036103) (lf 9297978767246163886132) (lf 14430036103) (lf 14430036103)) (node (lf 7315742763) (lf 8560172032700990390284) (lf 7315742763) (lf 7315742763))) (node (node (lf 9740205152083120300038) (lf 3342691) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 95119232770189) (lf 8855391997673941401616) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 8265105220901695832128) (lf 15101206673) (lf 15101206673)) (node (lf 1153054011731837160) (lf 1098959680723943444) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44531361898509) (lf 1008913529518686238) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 8264916056523206393896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 747682759824424974) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 114360215797796) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1237141) (lf 1008913531129298998) (lf 1237141) (lf 1237141)) (node (lf 16980091061) (lf 1116998272247398444) (lf 16980091061) (lf 16980091061)) (node (lf 16443580645) (lf 7231871349203642138632) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 13959299128) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3326265) (lf 1153051260938453072) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 7379409277394614468624) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436416009) (lf 8265096207105371308084) (lf 5436416009) (lf 5436416009)) (node (lf 139104127639725) (lf 7231862345302922264590) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1138699) (lf 3309941) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852390) (lf 7084324430306089467934) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1744981) (lf 8855392028460266979400) (lf 1744981) (lf 1744981)) (node (lf 1108019665060905138) (lf 7231862349700968775702) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1204243) (lf 819749701120606252) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 105564391079976) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353237) (lf 936839992360697894) (lf 16980353237) (lf 16980353237)) (node (lf 1024123) (lf 8781532974780047196196) (lf 1024123) (lf 1024123))) (node (node (lf 1288081174635470870) (lf 1080969474624847936) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12819226783) (lf 8265105209906579554348) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 1062924286098341896) (lf 7449927751) (lf 7449927751)) (node (lf 3211529) (lf 130855172161606) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786378424328) (lf 9297933711458680799248) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1044949476249747592) (lf 9298059833138968330294) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507192090799) (lf 1153029266276384782) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95117487743115) (lf 756694357259911184) (lf 95117487743115) (lf 95117487743115)) (node (lf 3691421747) (lf 8855247890182446678046) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 131956428636256) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 127553416003606) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981059645083369476) (lf 900815593925050414) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516157) (lf 8855401018067335692328) (lf 516157) (lf 516157)) (node (lf 942183) (lf 114359611818040) (lf 942183) (lf 942183)) (node (lf 1153060609204125884) (lf 114360350015526) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 417827) (lf 14228414548) (lf 417827) (lf 417827)) (node (lf 680003) (lf 100067235512366) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 8707908112678497615880) (lf 1908841) (lf 1908841)) (node (lf 3162391) (lf 135255768875116) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208302727) (lf 3293529) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 8855256889685120040976) (lf 11745468587) (lf 11745468587)) (node (lf 16040648847) (lf 1135043457754038326) (lf 16040648847) (lf 16040648847)) (node (lf 62129856913489) (lf 91269397528596) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96216999387275) (lf 136349106069520) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638464533) (lf 117658348077086) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254360342678) (lf 1117024663345430614) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023543) (lf 8781541974282720559126) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856606773254) (lf 963877534721294388) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295240175770) (lf 98967589650476) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1925283) (lf 9002641686692668473352) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 1153029267886997542) (lf 17249018097) (lf 17249018097))) (node (node (lf 99517145063557) (lf 2031811) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026930679425286276) (lf 16644423726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 7231862344203410636812) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522847) (lf 1098992666072973368) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 1153056757691367492) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1135024762163740739) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 9298023803242437673012) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 8707908114877520871436) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490004103) (lf 3309929) (lf 13490004103) (lf 13490004103)) (node (lf 130304812884133) (lf 1117010364996435984) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353681) (lf 8855446067257749012544) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011597586640) (lf 8560181044298291658772) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1225023080250851340) (lf 774711505823563816) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772796951) (lf 95668786282536) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728667) (lf 10403086356) (lf 1728667) (lf 1728667)) (node (lf 135805189939383) (lf 134151425392676) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10067542152) (lf 1135007169977540662) (lf 10067542152) (lf 10067542152)) (node (lf 4362592311) (lf 1117002670293975084) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 1153012773199069192) (lf 15906676933) (lf 15906676933)) (node (lf 3260675) (lf 16375513144) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 9003074085033454960744) (lf 2483200005)) (node (lf 1384489) (lf 6715371526736136437776) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 9298122882434240004148) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 1153011674090078222) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 8264916051025648255006) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 9298122893429356281928) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 9076536757075279380502) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570224147) (lf 11543273516) (lf 5570224147) (lf 5570224147)) (node (lf 135801968320663) (lf 7896107275837910876200) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054815) (lf 13154607172) (lf 6376054815) (lf 6376054815)) (node (lf 68727329366077) (lf 8707755005684329529380) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 855771350710796430) (lf 1135012670153392192) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702584) (lf 8855446056262632734764) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 7674728314962298044424) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 127557308317776) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1543577607) (lf 1543577607)) (node (lf 128104447385737) (lf 7822203192758487072784) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925323) (lf 131953610063926) (lf 1925323) (lf 1925323)) (node (lf 1974511) (lf 6051207677487115059220) (lf 1974511) (lf 1974511))) (node (node (lf 774698310208405636) (lf 819744752043212816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308936883) (lf 7896026205547059920926) (lf 16308936883) (lf 16308936883)) (node (lf 5839052823) (lf 138554572243056) (lf 5839052823) (lf 5839052823)) (node (lf 136905641205941) (lf 17181098006) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147925125) (lf 1008901984982138926) (lf 12147925125) (lf 12147925125)) (node (lf 417835) (lf 1135043456814514216) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 936856485035114564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249001663) (lf 17181229094) (lf 17249001663) (lf 17249001663))) (node (node (lf 1466531) (lf 14362001475) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 9297978763947629002798) (lf 1728707) (lf 1728707)) (node (lf 108807456308923179341512744) (lf 1153051256106614792) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326231) (lf 17181884534) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 7822284257551779889168) (lf 15772016811) (lf 15772016811)) (node (lf 130855843971214) (lf 8855337980866691924032) (lf 130855843971214) (lf 130855843971214)) (node (lf 1657386792662171728) (lf 7674593213570546450452) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10671497359) (lf 774708756708950046) (lf 10671497359) (lf 10671497359)) (node (lf 93089501971846011145191444) (lf 138549069316126) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167561) (lf 1135043461646352496) (lf 5839167561) (lf 5839167561)) (node (lf 13798700558169410289718) (lf 91270471270436) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12282159251) (lf 136351522775092) (lf 12282159251) (lf 12282159251)) (node (lf 532541) (lf 1116991675177533484) (lf 532541) (lf 532541)) (node (lf 1876069) (lf 6124985639985762959368) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 8560226090190170095654) (lf 17248952513) (lf 17248952513))) (node (node (lf 125905692565637) (lf 16913031292) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883271) (lf 1117009267498057774) (lf 56630687883271) (lf 56630687883271)) (node (lf 136905372803273) (lf 91268860657676) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309861) (lf 140753461166136) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286727) (lf 3309863) (lf 9076689904751377694788) (lf 286727)) (node (lf 8412526037914533249156) (lf 1080980466318344259) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736550504384708614) (lf 8855446057362144362542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052579048063144) (lf 127552744914956) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 22541129293831) (lf 3473761) (lf 22541129293831) (lf 22541129293831)) (node (lf 59926403964941) (lf 9298059812248247402512) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843385361) (lf 131954281152576) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074449) (lf 127553281785876) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 96217938911367) (lf 10940039198) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460773) (lf 1117010365935960094) (lf 134702859460773) (lf 134702859460773)) (node (lf 189121772027976) (lf 1044920334828765192) (lf 189121772027976) (lf 189121772027976)) (node (lf 16712130775) (lf 8707610890496253411364) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 12214362166) (lf 12282159239) (lf 12282159239)) (node (lf 499757) (lf 1116992774689177644) (lf 499757) (lf 499757)) (node (lf 7852630117) (lf 8707538817509052563464) (lf 7852630117) (lf 7852630117)) (node (lf 141304224686305) (lf 8707908129171172032550) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1335443) (lf 3424565) (lf 1153049061244076102) (lf 1335443)) (node (lf 127005338443943) (lf 136354475827296) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259986953) (lf 9298059832039456702516) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478765) (lf 6051207674188580175886) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13490004101) (lf 3162479) (lf 13490004101) (lf 13490004101)) (node (lf 1062952877763674252) (lf 1117024658647810064) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430150867) (lf 116561655005256) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395719213236274) (lf 1153035863748902932) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9731956873) (lf 954870334661230632) (lf 9731956873) (lf 9731956873)) (node (lf 65424633159703) (lf 98967321215016) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 11007123492) (lf 8389402717) (lf 8389402717)) (node (lf 141303956283625) (lf 1044925280483213348) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 156136825651220) (lf 954868685058244672) (lf 156136825651220) (lf 156136825651220)) (node (lf 4228243487) (lf 131952938975276) (lf 4228243487) (lf 4228243487)) (node (lf 9003074085041038983332) (lf 127552476479496) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 127556503011396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999399) (lf 6420241635954756255760) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 105565330604086) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930598572) (lf 107761669537806) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 7895990176750040891422) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 131955623329876) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101521842143284) (lf 7674593214670058078230) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7748434236364146507923) (lf 1008913530458210348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 117659019165736) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305041) (lf 15973179502) (lf 15101305041) (lf 15101305041)) (node (lf 141304224719085) (lf 1153049058962374692) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1843345) (lf 954873077803057187) (lf 1843345) (lf 1843345)) (node (lf 175926223011896) (lf 1135043457082949676) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577847527) (lf 8560181037701221892104) (lf 16577847527) (lf 16577847527)) (node (lf 3408145) (lf 17181573200) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764852231) (lf 3244363) (lf 4764852231) (lf 4764852231)) (node (lf 127554691580040) (lf 98965710602256) (lf 127554691580040) (lf 127554691580040)) (node (lf 14027415695) (lf 8855401025763917086774) (lf 14027415695) (lf 14027415695)) (node (lf 16040943791) (lf 6125057704176870785044) (lf 16040943791) (lf 16040943791))) (node (node (lf 25840603766799) (lf 9664225296) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 8855301933377975222302) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 1117015867118059604) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 134705544077493) (lf 1098960780235571222) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237015) (lf 1135014320159031342) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 7895990184446622285868) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 1044943975603830854) (lf 1876131) (lf 1876131)) (node (lf 17181884606) (lf 1062940778772758566) (lf 17181884606) (lf 17181884606))) (node (node (lf 88253503491431971867082756) (lf 15033983072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910645915652) (lf 109962840309806) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404873) (lf 7231790286609372577804) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490077) (lf 1044943972181000248) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 9002947964452679057476) (lf 1106053)) (node (lf 56628003282983) (lf 136353670520916) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023060679) (lf 1135043457217167406) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052578913616040) (lf 17181016076) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9740205138888510980100) (lf 3162467) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068532857727317475340) (lf 131951059927056) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16174948553) (lf 8855392024062220468288) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347153) (lf 891794094777892884) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6420178585566483398790) (lf 963859941058854942) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1098981675319574692) (lf 1117024659587334174) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1007709) (lf 10403020812) (lf 1007709) (lf 1007709)) (node (lf 136905775308983) (lf 11006312484) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782145171) (lf 963877534855512118) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 7822284272944942678060) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 9002749773083725561864) (lf 7852564517) (lf 7852564517)) (node (lf 141303419248833) (lf 1153055656166457382) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 872488965) (lf 3178809) (lf 8707908152260916215888) (lf 872488965)) (node (lf 127005875364007) (lf 138555109695612) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899512329) (lf 131953475846196) (lf 4899512329) (lf 4899512329)) (node (lf 13429788191944845590572) (lf 6125057700878335901710) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 110512261177481) (lf 3506547) (lf 110512261177481) (lf 110512261177481)) (node (lf 25841409253391) (lf 92369580261406) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 16644636744) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 6125057705276382412822) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026940557) (lf 1008913530189774888) (lf 14026940557) (lf 14026940557)) (node (lf 93696104703966975552176150) (lf 100066832859176) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1024093) (lf 91269867438118) (lf 1024093) (lf 1024093)) (node (lf 136905708437736) (lf 140748494667812) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 52228882882575) (lf 963877535526600768) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292335) (lf 8855392013067104190508) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 882780298319167496) (lf 7047274567) (lf 7047274567)) (node (lf 3383707) (lf 114362497499206) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 7822194185559232315408) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747652) (lf 7896107283534492270646) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13503521126143666995246) (lf 130851414065166) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3020038157) (lf 3539325) (lf 3020038157) (lf 3020038157)) (node (lf 1071961176664227982) (lf 7084360459103108497438) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098995421161226388) (lf 131955757547606) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664576213) (lf 107762206408726) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3556941829) (lf 1135001675037114412) (lf 3556941829) (lf 3556941829)) (node (lf 35737953542185) (lf 138549740404776) (lf 35737953542185) (lf 35737953542185)) (node (lf 843877) (lf 2097307) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 11140530214) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 303139) (lf 136352864206915) (lf 303139) (lf 303139)) (node (lf 565315) (lf 8855247898978539700270) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 9002947931467330224136) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 17181769832) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79187223900077411688054791) (lf 3178841) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 3154468875) (lf 7379517363785671557136) (lf 3154468875) (lf 3154468875)) (node (lf 16040681671) (lf 9298167919530025418806) (lf 16040681671) (lf 16040681671)) (node (lf 1974385) (lf 7305649324896429572116) (lf 1974385) (lf 1974385))) (node (node (lf 9961376916589078724614) (lf 963877532305375248) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 29140480991253) (lf 8855337962174994251806) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 1135043459767304276) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150688575524852891828) (lf 7674737329858134196246) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47830836371463) (lf 12080930868) (lf 47830836371463) (lf 47830836371463)) (node (lf 1466539) (lf 9297942734051098345516) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 140753058881640) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 7674728331454972461094) (lf 17249050865) (lf 17249050865))) (node (node (lf 99517413531813) (lf 2031651) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182341) (lf 117659421818926) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608430249) (lf 6125057699778824273932) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440927) (lf 140750776483896) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 1153049061109858372) (lf 1597573)) (node (lf 56628003266567) (lf 1080981571400237142) (lf 56628003266567) (lf 56628003266567)) (node (lf 8486466154191170060422) (lf 105565196386356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 1153029266142167052) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205152083120300036) (lf 3178857) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 130303739125925) (lf 1117009265484791824) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948497) (lf 8855401031261475225664) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367919587536) (lf 140747420925972) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 44531361898505) (lf 136350381883422) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098981675319459988) (lf 1116987276862521384) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810635) (lf 10403037198) (lf 1810635) (lf 1810635)) (node (lf 16577781975) (lf 127554355527716) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659209) (lf 1080963977066709046) (lf 10134659209) (lf 10134659209)) (node (lf 16980091053) (lf 9298023798844391161900) (lf 16980091053) (lf 16980091053)) (node (lf 15638241477) (lf 7674593206973476683784) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 15570108472) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1153055658985029712) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 86871082516496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874249) (lf 8855392017465150701620) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091621) (lf 7305649321597894688782) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739467) (lf 3211639) (lf 1006739467) (lf 1006739467)) (node (lf 11142328842320922066958) (lf 7379472335485979164702) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7852433477) (lf 9298113886230101524552) (lf 7852433477) (lf 7852433477)) (node (lf 2007157) (lf 7305649325995941199894) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 864785697394393132) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 8265006128515753967656) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553499295956) (lf 140748629434406) (lf 138553499295956) (lf 138553499295956)) (node (lf 1007731) (lf 9076680879959936892964) (lf 1007731) (lf 1007731))) (node (node (lf 1288081174635470862) (lf 136352327270435) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1564847) (lf 8855401020266358947884) (lf 1564847) (lf 1564847)) (node (lf 7449927719) (lf 1098953083654176776) (lf 7449927719) (lf 7449927719)) (node (lf 3227913) (lf 134153707094086) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 6641611572038928285712) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249731208) (lf 116560447045686) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175194343) (lf 9076734911060837531662) (lf 16175194343) (lf 16175194343))) (node (node (lf 95117487743109) (lf 774708755769425936) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031301390908245950482) (lf 1116991674238009374) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839151127) (lf 16644833376) (lf 5839151127) (lf 5839151127)) (node (lf 139104933028053) (lf 129752439291926) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12147925139) (lf 11677491246) (lf 12147925139) (lf 12147925139)) (node (lf 499755) (lf 8855446054063609479208) (lf 499755) (lf 499755)) (node (lf 843843) (lf 17180876856) (lf 843843) (lf 843843)) (node (lf 1153060608667254972) (lf 127554489745446) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1351843) (lf 14227767363) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 9003056017858387312648) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211543) (lf 17181802604) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13355786375) (lf 3342681) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 1116992772810129424) (lf 11611234443) (lf 11611234443)) (node (lf 130855844004038) (lf 109964048269376) (lf 130855844004038) (lf 130855844004038)) (node (lf 62129722695761) (lf 747678905762365460) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956875) (lf 1134996725959720976) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864357) (lf 123155906297886) (lf 64325255864357) (lf 64325255864357)) (node (lf 135254360244374) (lf 1117024664016519264) (lf 135254360244374) (lf 135254360244374)) (node (lf 65428660084791) (lf 1153030366324899862) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10256777031044682629126) (lf 1008905279020367907) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548349) (lf 7822230229749414133804) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 1152998479547695112) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 7674737338654227218470) (lf 17249018081) (lf 17249018081))) (node (node (lf 125906229469349) (lf 16912449571) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 138550143057966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899593) (lf 8560027917512914272268) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178789) (lf 140751447654456) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3408175) (lf 8560226107782356140102) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1135024766928781398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 109963242962996) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 9003056020057410568204) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731907717) (lf 3342697) (lf 9731907717) (lf 9731907717)) (node (lf 130303739076749) (lf 9298122862643030704144) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898621072) (lf 1117015865775882304) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1990771) (lf 9002902902068126203924) (lf 1990771) (lf 1990771))) (node (node (lf 1225023080250851336) (lf 783718705078321192) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339772698647) (lf 7822203205952626606120) (lf 31339772698647) (lf 31339772698647)) (node (lf 1663131) (lf 9933119508) (lf 1663131) (lf 1663131)) (node (lf 9150697582724241866934) (lf 135250937036836) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1302683) (lf 12885426211) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 9298059827641410191404) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 9127264264) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 16509747256) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 1153055660595642472) (lf 4630683653)) (node (lf 31338833174565) (lf 92368640737296) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 8855446060660679245876) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135039063399416036) (lf 91268994875406) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 1116987276191432734) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 1117015866312753224) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936101522781798484) (lf 1153011674626949142) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013707411) (lf 13087637548) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 8855337967672552390696) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843297) (lf 13288824902) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347516) (lf 9002902910864219226148) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1302673) (lf 1135012667535679552) (lf 1302673) (lf 1302673)) (node (lf 1441187619047702584) (lf 1117015864433705004) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 8560172030501967134728) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 129756331606096) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 2617319431) (lf 2617319431)) (node (lf 92919873962120) (lf 1116988374763552784) (lf 92919873962120) (lf 92919873962120)) (node (lf 1663115) (lf 16644489270) (lf 1663115) (lf 1663115)) (node (lf 16175194287) (lf 82473304375316) (lf 16175194287) (lf 16175194287))) (node (node (lf 94567664820362) (lf 864780748316999696) (lf 94567664820362) (lf 94567664820362)) (node (lf 12282388627) (lf 8264961087021922041886) (lf 12282388627) (lf 12282388627)) (node (lf 7986667543) (lf 16913465468) (lf 7986667543) (lf 7986667543)) (node (lf 136905641074869) (lf 891795194289520662) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295408773) (lf 1008901980485607470) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751533025017898) (lf 6641611587432091074604) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1892581) (lf 1044942876092203076) (lf 1892581) (lf 1892581)) (node (lf 17248936127) (lf 882796790993584166) (lf 17248936127) (lf 17248936127))) (node (node (lf 1351717) (lf 14362894422) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 105564793733166) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 1153055654153191432) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375389) (lf 891820483057057848) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 11208417415) (lf 11208417415)) (node (lf 15771984011) (lf 1116998270368350224) (lf 15771984011) (lf 15771984011)) (node (lf 130855441318030) (lf 1117002671636152384) (lf 130855441318030) (lf 130855441318030)) (node (lf 1657386792662138960) (lf 9932570644) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11745239183) (lf 783715955963707422) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 8265096195010743402526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272585) (lf 10402988040) (lf 6510272585) (lf 6510272585)) (node (lf 16712130803) (lf 747687701855387684) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 1135006070465912884) (lf 14429642899) (lf 14429642899)) (node (lf 8389140541) (lf 9297969755648862617644) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 666607515399782408) (lf 7315726437) (lf 7315726437)) (node (lf 17248821441) (lf 8707800042780114944038) (lf 17248821441) (lf 17248821441))) (node (node (lf 125906229436549) (lf 963886879429279828) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504451858498) (lf 9298113871936450363438) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 136905372803241) (lf 7674593209172499939340) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326245) (lf 140753863868472) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p34834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16411d85cf0376043c0088021032613c42538fa30ada157c1fc4e41914e018402d8e4900c2229c69f87ff1f460b1416182bd03760c640438089022201642338105000e064c0a181451a6b0dd4290854703962d061e58fba8fa305543e88830800f3e4c0ca8e8307ae3ed469f81d900b205fc01580551e260bd40038fb1088e165c5a08521094e0fc25a0c44721de1a447dd4007800e00042d585851de9229e3ff83190232021c044811100be016c042805907b2229c86290dd1ede34d472081bb021e11c40ca8011004239f47b1819309aa13bc27584090a423bbc1fb85a10b2e169439782651681437618c90dc914f229c71fc11900be38fc7aa50eb8b2e0fc284dc59d07e1425e2ce83f89ddf12d4261902105f23e0271fc05f00b638fa453c7ff0232021c044811100b602140ca8eef1c960c6402c81d90ba208e41ec8fa51d0a3e544538fbd087a165c12c84171e2a135417a9021096a0fc2810c0050002426a3e8c8c10fa1229e1628fc11a820b0c15e81bb063201640ec85d104720ab41ec85d50c9f16ac134805508e204140158143028a0dd429090211f7e15fc33886130bbe193c44b88bf114d408602a85a5053a0fe41048531116b0e340e547a38f4622d2777c7ff02223bba7bbc46309d6148277ac5df03d643c444c4eef863201640ec85d104720f6402d808508d6391c68b843b082e118c27585210a8e127c76282690d223942762c5a500aa0fd2714c88110ad1ffe3ff83190232017402f806100b238a47628eef218a3b1a762c119010e022402f806100b206547628f7703b208ec2e585c52042425c80f4ec582320224088805f00b601648628e411cfa06ec0878021032613548504e298ffe0c64043808900ba017c030805921d638a476281d90476172c2e28ef5212e3bc2714c3190ffe43ac02e805f00b60164862846b1c5143ae0438089032a43aa87ac54b0395428625c90a0a137055484d8506a1e721c4878c8c10ff143ae02f806100b6016486e8e491ea63a0c23681d9047612e47da85c521d63ec286ed0c51c7f11ac71f50cd827e0dd23ffd0cd063243723d3c7a70ffd43be2a3849e818b068c06250ed8222072a86ec11900ba018402d90dd0232021c044806100b6065485d90ed021a39247278e24a177017c030805b00b2002400280011c963ebc7aa8e851f2a11d40ec85d109723f0411c90eb1f7a096485d8f14a1db0654043808900be018402d80590012001400090ed1c4a39247a98f931d0611b40ec84b91f6a43ac7d885c50472096478990bb8b220bd485d83e4a1d7002400090ea9c4b022402f805b00b20f642358e3f1c4a174425c841709aa4282876c111091a072a727c009000211ac23484411c4a393472784b921d7160c2d585df212a0f92873c507213a0f92871c89b21bf22a443950a985f230e23f5d0a90fd5433686681190222031c0e080cf00b6018402e81c907560f7c18c805f010a0164871838f04ea0a840eb90eb04ea0e3c15081d703920eac86f90db093e3d4c229825921cd438e55c90e3174943ae6a08e4b1f5e3b4c7aa8375020a0f642e88143047243a60f8802aa1b711ac86d50e7847217142e88452a1cb14bc2948bc0a1a343443f550e3836214a429d87aea1c3096478a50df87560e3c845868f07991ebe3f587af1106150a86eced31c573b442358e2aa1b711a416650d98476172c2e7876aa1af173c11c50d583b208ea866c3a5073a433486a81c315c54356866811103960e741d190cd17be0e7486680cf073619b408690c91719434e08682cca1a3234444150cf82b2057c01550cd874a0e8c0e08ac3074a0e6c863877915f5432e6a0846b1a7d432613a82cca15742ac2a150c78cda1da2862c1d90ba208ea861c851118220c2860c76f0efa328285fc7770ef21db465050978b56425a85ec76f19b142ee0aa88550fa722a43e948a39172228a85cc6a90dd1426e84d87d0a16f1a3c3458fbca16b14cc1ca8756a1670024000850b213a0f82858c8c110a142be2e8823890db234443650ad8fc2221240bc8c7102d42ae4628884a153234446150a790ae22043fe50a5871e422a851c60308ad4286004800107c2427e283909d90a2426e4608870a133209c45e87e2a12f0024000858307c6177c84ac85111822262849c6170c81232641388bd1191424613a82c88c1f1704302460d8c1a157c307508f8fce2332455c0c70c46422a33ed07b0c56232c33e87a98f5222aa83dc38720f542360ed81dd06e9422e13a82a6a113200445f884ea0db1cd48365087873a41ba842c7a90f920472406c8450fc3231c3f047cba0e60efa3d5c7ab0f951e563ca880d04e5420e0f78393054142061ed83dd0a4141fe0a486b7099941f63158290a0f714bc3158742a0f30b6483bc27507260dd283ac52f034d41ce4628844a0e30e7c1ce8bd2a0df0b54196506d8a5e1d02835c5a107ed41a63fb9067917e2002425c3bf0f5b1eb4425488f8f2a223c2ae4821915a208240ec8d11039419625384cca0c707d413248c5918e2312830c3a10786417e0db905d9086416e46887ea8fe7222c3f9505987260a8a82bc39f20ab0df41e180cf20a721240d487e78f561f9a828c0cf03520474827c7e1118e1f1a1e3cba9019e2a421e2c3c706aa0f12826c52906fa069a825c53b074206d2824c62106e61482823c45d08ed) (ReplayFast.packedGroup 6 0x1a42dd9162a15f07648574a6f815629ba8e0c0950d421bf48cb880889a71c3c1a244cf899e145426951bf871e0a828dec137097205e428391bb8fba210443b51b98e1e13da1fbc3d707ed46de4308404a36b146c27851b38b2a182a8d8c4dd080946be01f84b9026e0f940bc884f0fab22fc3ea45538aa6153c460c31f043d21c61eb804f07e902560e8809490a3214425c88c110e2142a8d6c6130c5946ae2cb8606a35304dc0bc518189561482430d18110c1469e1ec8593009e10f41fa51a589d214828d1c04b01b5468637f857aa33f01842dc519d866a0cec1ba519b8a9e44828ccc43d0c11465e42088ba8473076411c4857806a12dc8bc86bf0f471e8c42b51958b8610f42cb860aa26b000c0bc409783a2017c04ac5bb2269000604a8001012d45ee8bd863ea3271aa43a386e8a3231f843f6518f84fa0dd2892d12510a1463601a9178a31707442de821ea3130f440e885bd043e10148c3c31909aa1c7a2dcc3d10b72136c202518580a606728c1c5a107e9227e44f8808a2cf16c418f9167224645f28c0c881100d45fe42d884ea2fb15fc2ef517b8ae21ba28bcc3cf0b1a12dc1f251778f7a2104431840288030f442005175894e13d28b9c6a90b4215ea8b8c4b907c941ae1eb906aa2df00d4049516d809644f28b5c32722cd227e420889f0bb505de1e8840502ee45a63ec885e8f7722043dd43478b9a01dc20b4345868a0da41a35105839e44128b3c1d122c91f1645c87c4a2cb16c4034821ea2c7074409b831f043e45860bc915f900a1f6645487d8862f07d40b18313862e0d8c189515d881213c2857c083215d22462ae86fb1122230445b515b8cba1d8a863c3b7218d456622385970c0930768ab8c1d07122dc28abc37f06f20dec5bf46f387661d9a003c709000d1bb60eb804d0401192637985630dd9191632485610c89232e4658819915a20628aac47d08ee030c08751538b5e177a8a8c26d0571453e2d2820889831304290514d8d521baa8a5c3af067d45262ce909290b722fc42d840283d3073c01c828903d1451e05d810e81bb02ec06e51458d521bba7e0cfbf1f8219c47de514383b208ee2e7823aa2830eac86443f987ae14c41fc483f86be213441f482d917a20b289fc2a3055609dc06d513d8176036a89dc1a301b544e625486b491632304458513783b609dc015512180c2448289ac321043d44ce00e857aa26316f4201c3d1080544be3fd88b3915222ca896c2d906e944ae0ec85cb0af544a683387b2a24f01c488047f981221fe4892c8c10f69448e8338896a2430f44201911f8122447642d88bf0f65446e2bd86af0a4144662df8606a22f0d7c42188d1106d44560e790a703d9444e1cf83bea2230df41e0510f86fe1cfa1f1c3cf07c5379e01c80411bcd0ffe1e883fea21b22fc42d510b839e07a239fc7350e7d442639a83850e7d441e1e7858308560f8a355c6ab0a41441617a8585007a07aa881c583085a177a400c351100222fc417510184ea030408750ff8dca1d5287ec1850379038e1dc876881bf037c00880e2a1f71c6c3b350f9875a1bfc87bc7790ecd1f461cf87d0a1df1b84367857aa1cf0dfc293853921c3150c1e190dd9112222c42450c3875a1dfc3b385c7072214cc3ab86171ddd42ee3bf90b3875a1da2850c4bb034d408622e86630ed20dac3104eef8eaa1d5c354859b0af51e6602983f28f2f00343cc87969c9f1bfc3b34e49801200048734e47876e1daa69ac59904b218225a0c58503d1001e1d98764800b001408c805d000e3b4a453c34309ea0b642538164800f229c002c11900c200147d7800500be01840038f52858712fc2618520857b14fc0e540878f5e06ca003c00500c2016c7248061000a34fc0038059022206ec04482bd06720ccc0438374857b119c69f8059022206ec04481930042050c0a2810f058634d2043c1111682021c0e5408981820af408740878a963eea003c4d5000a021c044811100c206540c58e8321423e8c77782c508ce04140034e3f8b2a181a715c2e106e9389636f872e90e70f6422085c3082d1ffe16c8340800b001471f47d186fe0f0a327d0f110610016712811900b6392c002833d067211d43b540059c4a04640028fa500b6392c2e881d907b21ffc04380890222021402c90c504720b1415e82c3032a3a147ca864f087a096420b8f1509aa0bd4629902109763f1c3938fc28c9f3f0415681bb1a820f643278fbc8f3f1e7c4398506800b046471285d103b21ffc0438089010a016400290c5046e3e541ef85d107b201640ca818b1d0a105c22b8e2b21c1001608c805b1c4a392c0dd8d410ba207643ff80870112044404282bd0586391c11183331f2a0dd41ef83d900b206540c58e85082e12e422b8e2b1e2a166400282e704060e3c0e5853f2165001600280010fa20d42723ce250232021c0448195217538ae2c88009000212e417a83e521860d42712c5d107b21ffc04380890222016c042805908d6345c7128e470876105c23184eb0a4243bc762818b165a09a42ff8c529c4b016c04480870ba20f6402c8e25082e06547274e25881206547124833915220ca3ffc1190ffe017476988a780ba018402d8e2a8fff046403088a71f5e229c02f80610ffe3d4a77ac3d707f139061eb81d700aa00aa3ffc8a70ffe0c64088806100b639047248eef83b2)) (q (ReplayFast.packedGroup 6 0x3c0c7828e6709ba16bc09b84011506217c3ec90df2352142418c8489197205dc073866117a52186031831f10c2091c79d8e7122621374454c85f0fb246a2430c31f10c23cec73788a91e7a47fa6fcceb71cba3ae475782470b6244c4155910d1d6a225c8fb917d1d7537de18f88609be701dc83d90510bc2010c0958261016537be05f80da9bd73c8c73582ab1e4d2f4e5e9817117d129be78a8a6f1bed313e342860494df29bc6274de584b601d40594c4fa3823c52537c5e1008601dc8ee48afa1823c3a431c7c50f3517862f081991e2a37dc4318e27189e379471b48638336218c8e48f150bc237dc0cc8b4121b2132c0cd91c914de22bc6f2c4dd195122be79888af1cdd29be75a8e5d115f12e465348639e2a06642f088af08fa218c08a8df090c737dc537806303363c4c26e8a830156026443185cb04720c6459e4a6f9bd63ae475b8eb50b5e019c01d917f220d22be78a85e11bee066403b834720f6066c1a288af00c6379453781151bea37cc6fc8e3b1bdd37967a28f05064e3792537ca6f1e4639ac7968eff079e160c1938ebc94df29bc7808e671e160f3c2c183231d7b137c8d74a6f863e091c5378b2c915f3ae47598eb51d7a3abc2c18065115d38ee2c188ae9bef421c03b90512311313e7138077068e41ec71d8e2f064e137c1a28c4e9bcb137c62745e384b618222f0d1ef0092066c5a090d907ea0fcc2d084cc8a9f178c2a785e0967b1374200885f0fb246a473448638336379408a92010156218c7578f051dfe42ec59e486380ce44c443188091d623c3c4608f169bcb37ac6fb8def1bca37cc901c247063e13748af52019506137426d8ebf0eb63af28fcc4c720d547be03b804923bb105c2af83f4997732ec0b88c52a39301dc82851c188423c4a8dbc59707e9467e75983271e59464e18f83211d79462621984291e65460e42183c09e7b47dc79e45dd8b0617728b9c5c9082d218689888612315459e2ce83f4a1b3146c23c50c388be00aa860cf172177091c77e50a18b9608da843c42908423cc283ec7d3001941ee2e88416a0a3170c20b4b418a2e11e2468c06d2311231e29490a0917f0f5c8e448bd887e460a0bbc06b02ed215e21788568cfb1cd433e48b9870e4142457c5b123dd139603684e4915b01b48db48a9848e459a44ac1d921b1224e1c4907c9117108c8ee4889864247022a9c0690aa522061eb917290ff073c5a0487da18642ea43dc77b21811d1639a874483db073c0f641e7839e079a0f5c1cf03d50f861e783e087cf0f3c1f348798692421a110c1d1044108660e88218880b0f44202421d83a2087210dc1d1043521d639a907a8e831cd43a0440787a2101a3a1c7350e8521a621691f8909b1c848c947f5909a1fd23f4c84d0fd11f3642687cc9077222c41d406f911601ba420c88b11111e76420879c8f4b21043d24835908220d23dec8410f79204e44088128f4322043d04867910221d23edc8810fb5202e456880a8f9322b43e44827917a209a41cc8c71071203e463880e907b234441e482991a220a216bc8a905ad116e45c845a8f6322e43d84825917e20923c9c8bf0f251a9e45786a68abb22542ae486591261572289c87f0a2520f643c8512907721f4289483990f6144a22dc86708b52096432845a902721a422d435f907a0d7a408c83b06bd203e41c835e85af209416b4273902209ca3d8c80f04e51e76409827280df1ec4037400d8f3a00323cdc79b00191e4e3c9800c8f431e8400647a58f4a00328c5c06d23150d1e1ec8346a29f10948cf458b83ae453a0f4c58b03d144c603691309bcf00f46f350fd833e43f2882c24d22091e661eb8798a1370f5c84d509787ae425a875c3d721d534d62e28d34811301ec04441478342051a140c1db050108de0ec8236846b076411a420983ae0822103c1d7040d080e0eb8202840b075c102423383b208ca1f9c3d707e5105e1ec841685cb077417244b387ba12ca100c1d7040106f60cf81bca0db0e2c83643f587ae0fd21f8c3d707e1435e03f90d6a39b17348e650fb876643ea862c08321893b161eb8ec4a3ff3c0c79885b10555465e25384f0a24705ec01542ab885a465a10fc5b103a2448c10f42a5854a0d9415551fd8a2e11ea8c1c04907b2460a8fad179213a142a8b2c51306be47d443e515f80d207448d4915f22c945c62169170a3f70f3c2c1842d235d47e601f9170a3ef16744385079875e41e28fac88b1079202642088089183091c46051f38c2e411a8f8c6170af5465e01f9103212a45c23eed1970fb947be12380952247448c2ef50d783b20cf486b51ed8f2e21728ddd1bb02f145c61e7858322e147ae0d581caa3d320341de4b3d89ba2cf28d8c3d12361479e0108164898b050429044c1898a13028f2c1d1056208721f2c3cf07c9478e0e8821e918307442d888c0a3c30e541ba51df8226024211dc07f03b20cf411d51938b36464a8eec58122a5476e0188092a3b3041401551d7817e14828eac6190a41474e2cd86170e8e18fa8e8c66d1c8d473e8928092a39b0f6404084ef082d458e0349162a397062c1a251c980a60fd28e0c24500be16ec8e0516187ae165c02483f490030c8440080948f8322fc3e044e5864e13948b0918a906f234441b835ea36f13748db51c78b26471630b86810c8546de1e882450b7a46dc18f918aa387) (q (ReplayFast.packedGroup 6 0x494e0a49252a44b09b491252a9906e205414652a79e423f5c952c59f04054a86315838910ea033c95052a3a39a11f2950c8cb0525232635e88c8a53b125c94e529f8eea197c003529d8cc203fc23d529b8f061b643aa529988be03dc0625297845a452a94ac7a110c94a4e3898719252318e4319857aa51f1adc836528d8c2e166c31f528b870a1af43a0528983de0b6c18652678a660e5c3b883b30eae1d9c3b4863524cd497e1cb925ea503035c940528784ea03fc33683b705994a162838344a5070b640f7830ca5030354015527f83de097a93ec2d9062149ee8398740a4f30efc93bd0730e8549d61cb878324e714cc3aa527182c21332464c38511921d02937c82d0fdd497e299925ea4db16841fa526b846a4314334847ca4d3172c11a52678b8e3bba932c4ab028d498e1208f56a4c303e4163525f8f0e492a92ec38b24b714bc3118742a4b307bc1875257894e13ca92ac4130af5494e35b8310a4a30834195524f80f600aa926c415031213da925c63b0ead232646482fea4930dbc1515247894e1322922c36b0545490e1d582cca4830b5441b523f8b8a08d291ec5a3040548ee150923984f218fa91bc4cd0992014c8b352358b361bac919c5710c7d48c611182c6a45f1664101511d80be10942de8093223a1012916c4b9007e427c1f2522b8b3248a60238204a39311148e451998b2e46628f0d20905ee193a8edc6ef0dd20b648f0413f827e0b92162c07b058900160028092a39f207c15c5171a39e45e2892c03123b644948b8450780f6141a913c5b12205489641b8815052122fe2cb88bea17700c421790ba83cf0bd40f352138b4a484a911c00f040d1ab61ba86ad05c948862d280552129487e3dd808ca43b01442d1830b040d486e02783f2a433169402a8ef4a24300bc890521785020dd230fc61f0501477e017805b23bd00160028000a42b10ec762521380aa0fda785cf0b03d5484621d887090b7216c3fb520f8b2e111c43851f980a647e28fdc59723f548362388520a4130bdc904520b8b2a1c9c30251298b6e00bc0899128a413163c0f552078b220f8a902c5b5005e0464890520382c20c42900c2d90685193e32783509e173c2c0aa51ff8b6e017c08b912985620244894821ca3f710f41fa51ef8ba208da8f6c5b500c200bc08c91dd8806470688e808ea37b1e4c8d8c7bf01a546be01f82f503d54626034831f23c545fe2d18206a2fb0b641d78342a2d30e4c845515f82c24192898c17f028d441e2cc8204a183129c29047a78082164485d82f510b21e9c0f550bb89720f92850c4dd08421012627c5bf189d425611c8237040e41e410250878b4a081a7a2c049089202ca79ec5a504091e7e3cf885e9e7704dc05b80371e6f0f448f6821e9e67011c1004f2d80ee11140594f0b8fa61fea59ec049089602ca551c05f0492476a54ec5d101fe08da537ca9d154613ec54b42c5858a172c86a4507858a4282258c4b10d62051a10fc06b236105de718821f0a0e096c03a85c504720c640bb8419033606645378067167a3ac26fbc3a9079937ae40c88108a0f37dc0338f1507f605dc20c844f00923c5c2d7840310be443486f88971bd63c642ce8ef5096a066428384dd1d613c1633a8f1a9dff0b641864ebd8b9e08da713c2e1227137de789821f1c4e42bc18c8177087e37dc78b4ebb84fa15ea6fbc19b02ee106478a81991bed3ae6166836f04f600ac0a38eb78a3611ea6fbcf111d6239a42c1806310d247ec85884df10c222647908df70eb617642d58f1a8dfb137c37e4eb38a3e11e2263c4c71de939ce84a85d8843f087c7184be98e4a3c8210fcefd02ee10640cc8be91e2a3ac40cd821f089644c4788885f21be13747398e6897d305dc78a81990336087c537c4451e25087e20c88af043e3ac45378efc843f3bf4457806508323c4c21f821f17d23c5a757c5bf0b261a043034e738972141a733c4b91ccd39c6858803f09720f8272ec5950b821c8c3034e3b87660dd271cd0df10bd23062dc84db118138de29987509c672d042a64e2f8fc241326f5c57f0cee1762460c85f21be1422431c0691181214641e87de85572144434421f843e3ccc7a28eb910c639c419391bc843f16c46f585830556087c72e83271ce537ae75a8f371cda0c9c26f915e97d316c46f5889720ce066c2d88be911823ad41558e5c9c4f02c40bb4e238a62132a6fcc75b1e3537de33a8f1b1e3e1d6c7904df382d61e5a6f5c5df0a9e160c33a8f350eb63ce25f4cf270b6237aa5e9c03b220d29be6fb8f0e90c7137c7a2486189be3c7a2f0c86301e105de6f98a6f0bc2010c0cc817710c2389c71b84dd00d6066c0958e231bca38cc717831f0b7a46a48b4840490c305dc6f98a6f0bc2010c0cc819b025637947898eb100ce1374200885f0fb23c3c77e8e69063e46a20bbcdf314de178402181991e2a05dc03a88611c4e38e471b85af09ba01ac202885f221a437c44b8509025602cc541823d0912153a430c17700ea37cc53785e10086066478a812b016608f47898eb100ce1374541840110be443478b90df112e153c244850882ef37cc53785e10332066c09581771c4e388c7198e391c5e480c71b41779e2a11f44308eb31e4a39ac7938eff226216f426e813710ba2a0c0bb90b101ce21a45f48f230cc247dc65c86771e5121866fc806310c2) (ReplayFast.packedGroup 6 0x23be0eb8047005523b64f3857a90bb47340ce45b3831606722d4c425085e35622c4c033005e34322c2c05125d91076030911f229d028e47784fb11d9028630b912a800b107468780a11a8634e40518cff005e094421c80050f6a1eec85890f1113a16141eb83d91a7a34fc2d791028b0b161469e858322f2489c88185b31a9234ac2d485ab1a96166c35481d923e2351a2c2c1a1034639042c48d27005616140ec85df0b6234aa051c0a11a8634e4687841d10ba39c40eb81d91a4e34ac13080390b0a09342d889210bbe226444b90b101460f8c69f843f1a7939c60508d431a72107442e8e710342068c01583d707b234f469f85830336066468e8d2309ba48b2738c049008e011469e8d271a3a09343d3485d885a217473850bb87ae0f642294e71883210b458fd1671a7921760248d3c90af185c3b445b38b5a177a2c6c5830b0a34f402a8d268b1301540298d27220a3472050c41d0342068c050858900560f5c69e85730b26146428e8d4f0d1618fc3a38d49099212dc4ec4589883a075c1b38373054215d42c985890c85028e0ec8d2b00da16f40eb8d270342067c833910d043e101469184d503260c6469c823f2315028620e8d0f06e60db400b8015005a42ec69e80a1047a028c67f842f0b6616342df85c50b86170469582c91a7e352c02f90db2382453a2c6ccff1a7a10bc346859306ce0db40cf86090c0e11042c68d3f0c2e01846a385b50c22023c088848d0806072c42e90b1079a46343938d488c2310bc3da87b3216244348c6914f1a921c8c6a545b3a17634f40518cff085e028411e802d002a005c20e8593163e16cc34086171d5e16362bd863f0d3e1ce43648d490b1a215a2d9cd3d079e164c28c83710a3a351c2c486071a9e1c9c3928d4909921ad46a5858d096e45e4350857b0b66274c4278611111d2c7e28f85bf0b8611da051c41d2176028411e80a2825315a432340a39a7a011c0228d1d06ce0dcc1508d0f0a32147425c84cb025235042149303194e033c0518a888253164c28e868d089a18242e185c11a7e352c278841b09b632ca050c41d0b260dcc1b380a10d02185c0948cff008e297615086428253028420e85930c2e1a0485d81288bc7018421787b50f6642c4886918d0b7235243548d4a8253021469e8d0f0a3214742f186431a3a015c26581f109722d12050d0bb1a7a00b468780a119fe10bc09485e3885e00b40288d27240e21643de8004825334740028e710f69028685d8d3d083a164c687837306ce146428e8047008a0a8468e84cb09724474346844d014217142f140a19a8e0dcc1b68d2b059204a468b82b1163e2d9405080cf14b9447685d8d3d008a347425c851d0a32132c0238d0f1a822d146938d1d06e60d9c1b683710346067c050825b059234e4186810f05ea345c08a8a66a1771074687837306ce015402482a11a4e33fc54e90baa1b7068c0cf81110226043c68b50bb809233fc01690db217617142e185c11a5634fc6a584db2239436e0248cff0b261064223843d1a8234fc8f691c51a8d42ee0248cff00a6015469385190a3a42ec346915921d6191436b84cca17700b46a08119086a00043da90f11a9e1a2c9058d49241234e22c4c68b1a9d107620e8d451a1e162469e804919fe0154693802d06e60db485d8425086a10e469f8d411a8611ac2e190db1a2e016c08992ff047a090411b8d2aa177012467f80551a4e00b454e92fd03d12a761258d388b13343c6a2841d005a146428e83df0b124c041448d27008e014467f8d1d099610bc85d84b910b21ef40678005011e2a2411e806100be016c69f8d2b153a345a980c41d06ce0dcc153930900a234741ef85190a3a4c02984cd0f1a8a1074016836706e60a9c9818cff1a4e162469c824b03d21ff4714842f07c54c0e69380451a3a4c0c17a8d38a6070d9c1b89302a60f44541f1530588320002981c30d16e94c0626584b917414bfe0f4921fa43e1ff297ec7fd0f76001297cc425086a3592094c1a3033e04a297bc3d908fd10761b38373054e3514687841d1a4e0a2497c441d9a1e35141b38373054e06840d181d71c824bf40158d3d047a0f642c4803b1a7e24fc06788e9083a27141f180af10b233fc3de92f6883b107420f8d4304ba33fa97ec1a1034608140eb856500554bee1d083c0a5f306840d1893b127e00aa131c43f087a098a094c129021d4bde0308090a1ff14d41ca90fe8f3f136c3cf85b8a5eb05840ce4a858a022a12979c59d0b36132230ec61d0a414bc60ed81d9058d4bbe25384caa5db0c2c10452eb84f60b32974c6370c6215ea973c6d10dc615ea972c56b0abe1bba971c2232296099c1b7868505914b8629492dea15b14a496f87cda15a150a1abc7cd11190a4e28d84f4851f0a4c1ab828ea5bf0e1c06781a8a5bb3e442178d9ea5b703ec20a847ca4c30d941b0822524c14b666c68f4304923c1a104c5a304114b5e38385ff0e614b56112825ea5a708a412f52d18cda0b2a967c3b7059f1c1c3b342cb859e0dac16552cd82fe13d2965c0ff2593198416652c78eea1c1c8ad52c58e0e4742961c07d082d4b061118344a57f1dec957c65f2575314e38d92ae984b30941a48c52a57b1ddc95dc3b70ed14ae640e82b2a56f173c11a52b5895e051a959c51509e94ac603d8232a55f062c1a152ad85d220da955c45f0189)))) (q (q (ReplayFast.packedGroup 6 0x350c69f8d23084e137454144279abe436c2198d4087c717740028d4507c601dc21340918b2202422eed3012275024602080908b1301042c8910a884f147c038847e883b007c89943e3803a007c2c986170d0216fc2bd860506da0dc428e86ff0ece482c35a409187c6429c8854001884e35046a285dd000234fc42d89ff012222b4687802f240a107456e8d46812335142ee80011a7e216c03089ff03461624070913b05060a7c0888d2701221ed4878919b2215109e6a285dd000234fc42d8061084e164c4ff81a30d1a21fc69e87f9006a34fc030851d000a22b4048841d0f6618442f18d4b20ce44342e088d10c0e34ac114807f09e61c7a43fc44722cd216e20c841f163d00062ee8d45000210d42178d411a5e34f2000c85b00fa345c1ec85dd240e02046918d2b00be074404289ff033e21fc4568d0f000200bc05b91290f6a351c2348133082a10345418a3511c237ca43fc85b06da0f642ee920700fa0074695805f084e170c6a2859313fe16248d380931a7a1ed43d990b120ce45e468d8d491a8e185c340857b081a1aa4905876690b70f642ee92071a56017c21389ff1a8a06840d18005005616248d381d71a7a349c2c8842f01261ed48788d13221517760078005009e34f4217800f000a012c68e804d1a4e013c69e89ff0f4e34e221bc591235d109e6a28427086e10648fb8d24886f10dc6a1458d83ae01340154437884e163421b85dd1a8a34f46a0859d2421177621389ff1a8a068c2ee800f00b21fe689d80e102220a0c14f87f88bbb17742c683d9084e27fc695805f10b6012c8928d1c90b727fc0d081a3227600ac070811103ae0a0c3fcc7f91a4d17762c68427086e17742348d408bbb0f64903804d010a0dcc1b685dd059a09a48e045dd87f6432a21bc4270b1a216c21b804f009627fc69e8d1d0bba345c02d91248bbb04944ff84751a8e16ac33a85dd113243c468c80de886f16341ec920710b6109c4ff81a301c244ec1418111086e21fc3fe87bb0122017c02d81251a2910de6a281a3086d216e21385891a89163621389ff1a8a068c69f806110b6162404887b50f7643c444e8d1901c216348a94d1993fe3514141829f10fe349a2c4c1a30b11216e03081a30222216c01680da90b704440d180db022216bc4ff804d1a4e037c141885b10fd344e14180e08b1300b401984379a4e0a7c0704427886e34fc0028059115a27fc6a184270b5e44842d7842722ee47bc6894437886e00140418d1900fa003c4ff8d4508d234bc2c48d2a9a5f10ec8b345899a8e16240028059115a346c40387bb012234966a184311a79346e2db821d0562345a68cc00500fa020c02c89ff086e11a490a8d471a7a34ac68b8d431a1e10c48944437800a01f4041808113fe34ac68b8d431a1e348c6a0802f086e47fc8ef8d470f66419c8b58add9a961d6c6a74a9da1561d0a4ffcd45153a27fc67f4a9d953a350c1288d38953b08f41b385190b26346454e86170d023abc392872315b92a766a389ff047a2a745398cff000a346c0418d3f1a4a106469a868d25f134962da89ff047a2a745398cff1a1e00bc0028059115a477268ccd1913fe08f454e8a7319fe001403f8d1a9a3334644ff8cff0b8a346a68cc23d0b262a745398005001e081c00f89ff19fe075c1b9836d06e214741a18d191a3601ec11a82cd0c2e15ec36686b49a3734ac1228d389a330dc428e8a9d047a29cc002800f220e164c00f89ff03ae181c319857b0d6a48740ce4a73809a29ca54ec9ff19fe2a746934cb39a56349c1208cfe95bb1d5431f4a738b3e0a7c10249ff8332066c97f9301047a14746598a730896111427989ff1a7e348c28e85190996068c0d0807503b200ac26e8a031a3a12e469e49ff8a3a13cc1b68371067e348c4ff831f1a7e137404e81a1034626344c7802a93ff147428c84cb0342068c68d8d3313fe34c2539c23d260232cc6908de5016601c403b8d2b1a461474279837106da0cfc1b9831f058e34fc68b84dd15ba29ca659cd191966379403a812b000932ce6978cb31a4304ac04c80049a33348469281a10a3214740d1844b088a132c6a884f31aa627fe25c84dd140627fc04e802a9967349403481d11a421474059807100ee34642798d5309ba16f465990db23ee355468984211e7532ce69085190a3a132c6a884b9083632ca97fd2ff2603003c0218004a5ff350c97f8d2b048e34e297fc075000a04ac89d511d8342068c88e45738342068c2b991658aea00aa0d6c1ad035e4592785c58f05f63c2a97ed06922154bb61b983670346036c06f804d054548b60969227808602ca903c1a103460764041802aa3e30a8c06f47f98b2201043fc910aa3df094400048ef8342068c47742198832023a076c1d10f82419c10e821901da155c0b48792a3db14bc1c58742a38b41741e051c1810647ba8b1c819108d45660cf81caa2570eec0e550f5833e43d283ed07d02a9447e38384f0880f16f42034d678b7a458a456c00506e60db428e8d0f115a345c0898cff00e601d403b8d23058e34fc27984dd15bb34ac691836d06e2067c69c833f063e2b740738bd6915b01c403e807b00f233fc69f8d2b1a4610944568d389abf357c2168d669abf35642118d5e9acf106c6b3511d8aca159c01550db8b3a012422483f49ce30f6423b4e418eda1d52686c6610591) (ReplayFast.packedGroup 6 0x4cc29bcd05d03614dde1b782c8a6eb4dc40e55373901a0f0a9b8c1831aa94dbe82e83c2a6db21141e2536b8be61a5a9b4c3131e7a133a9b3c001115a4d9631192ec86b30d6466b536382ce06729b0c39f07422b229a6c18503954ce630b82a294470e4c1b78301054124be1e1884507263aba1acd34d06b24ce4497875d0e4a1c143848a230162099c9a181caa6bf040c015534384762254883c07b06bd288e11a90ba944346845de492fa606072a3afc603220d0d669a68c2d125e1d6c1ac86798bee1b743974359985a4d34497875f0eb6192c1bf835926864c641e188470f52288451185d50c0619e4934862b16d22e1493d8b1494470dfc98c83c3108a2314511872e858b0b1444a935b80fe06f2510c37f26320f0c42288c512862884105935b26bb180c39753438c960b641a183410416172c03f82370c06250c397837f1446233c3d687d1212746645b44943977a301c1cf826d0fa2196415a43598ebe1d6c325837f0726250c1ac93190786211442387e10f52424c2ea86790c464b4e8ac924f86de3aba8acd24f054d42ee62d8bf124f62d22849c37f26320f0c42288c5251e1cba1acc39305b20d0c1a085cb00fe08dc0f790a10c060c343668359032e42ea1acc5cb03b20d642bd827906ea0aa4025857292870e4c1bf8c070fa22114462894314421cbc301926926b5288635b86df0e8214ac672494385b23aba497c92f0aca159c2b09342925f24bc84981cb077234e472785c714423f5c3158663128528863318a20925f0e4c8ac81cb0c06067c1dc8d39211a1c243918fa10cc624bc969535b980e31ac5ab927b841a0d347a751598e661b34398876122b2171c1c9908d06fe1adc331857b12c242043e8852324f54d369a68d4ea6b333dc8cc8bbea65b2e145da932d15794d363368c2d23a24d340e5535786de0d941b98ebaa69b431c39083b7021a4d346aa535586de0d941875353820200aa9a8c1f7016209a29a7c15700554bde1ed92f6a69b0b341b78365032a0c42511c6b70dbe288a9a5c2dd0d69288e39f87410c5614ac5d64947861e0c4402882049287250c4a3857a94432884511857aa69318ac5d253478e864d1690e88cea1930edc08690c89c8f1c1c72353438dba4b4a9a0c45d0c41265616d802a925f26541a6892ea67f06040de472b8dba1caa99ec19503794cee32e9338864b0acc19281b0a673038c0e552ff8e324bfa99bc7ab10914cd6357871ea667146c23b533185924c8c166532f8b9a1c7a996c17103694cae13d82d0a6530edc38c87131d754c9e02784569d77423475d8374a64b0e841ce8adea6330e7c98c532380f608e2990c80d07894c7e1e2931d908a1f848d08ba4a52719741d992930ed54c6e2fe87750d354c661ce8bd8a62f0edc864531585ba0dd2989c5630abe1c7a988d17b06294c3e1ba908d04f215ea738c3db1ce14c3603f8894a617013c77a530980ea08ca140c0c105014c0e1dc876aa60319ac2bd52ff8e2615ea97cc775218d4b4e399872d0bee2382945c70923a14a161ce87caa4e341b492cc1490d6e133a929c65f0c021a5a927c0c71a3148c61f485a6a45b14f40db522b874206da910c65f0d2948763d683c2a42b07bc691830ca42318048bb520785b234c2902c1710a7a06d28ffc39303de348c18a51ef8292133a8efc161099d47761ce83c3235f21148d3c7e1234314bc96f519b83060d0a8ccc8750a5e423c96f518d8a5e1d0a8bdc36f055145e60a490748e1b1c0c386857a8cb3207442146538ca619642bd5177816245b60f78268a2d70e4c0fd916784ea0a8a8b0c40909ed195632a865b0af51ed612b87b4855710b415545e38b1e178a629c3b318a5454e25792cca267026c96950a187264962551c4391545079e01e81e69bdf012c6f7473780d64282353c7370d4d0b5e0ea82d684e7074c139479d83a61e723cac1d30f291ec60e987b088b70f4c22d481387a6204a412c3d3104934ae1ca8d2a9a330e2c68c489980ee2262894c52b251544962e19198a24310bc8c651098f964422263c5a1098d3cf602a8f3ca197097491550ab8896458283dc08320f5162e02a858aa0fb0edc335822721213cee2a5849e9d5f0e2c29787e1118a069c929906c9be70e540b086e506213596111914a9abf0dec1de4d598a5a4b7a6aac3b5021a06f26a9c2db1a4135469628d4f8f22431a6a5c65f0eea038a6a4c34d0789351e1dc876b03064a141af4d438926350623d85170a9934fe05b803720f934f61d792309a730ee43b34d338dbe49c2698c18307620cfa695c6d90ea5349632e80e29a470dbc1b181ef0545348616482cd0176493a68ec39324920c3a68dc39303de492492c4d198a5e06a268bc6690e0a1d8a68ac1a90fd2233c3a14d138e0e1cb2687c4930a9933fe03d9142963f198c2bd4add8f5e06da541c3b70cbe1d92470c705234123461dc80e30ece195c8d0435f877206f218dc39d04da0ef41af831b05650d662cd80a0866304948b6432f86620d641974899888648b2263c053098d21fe2e7823890b711148b047f9808216441f247b580ea173c910458d8342068c2c646118b3645ea2f1c2fb03d5177636b875487c701e40c9400180020f8c67f4427884e35942148d58884f106c2108d5c87c7348498083e3227600121f1c09d1a8a14742ee8005115a01dc03984f307c6)) (q (ReplayFast.packedGroup 6 0xeb41e645df8832177aa1bc26904c250d603a9142a8670eec42b54318e1234e2a17c4bb0e8150b625b8fe2a1a709d4869516b8c7245aa869c3b521a550ae1da865f27b64cc2a14c36f0619509e32e93b2a84b0ecc38d940aa84743642795421a56e4314119807f09ed507e6c882431bb150761dc877527a9506e89786c4a8330ee41625417908a1f429e8d3d118dd5056150941386de0c52a08c0e3267a192c07282b8a81f0dfc3a0540d8e361daaa05c65d0ed5502642183c4a80f4b7c5d250d38cc2434aa02c2570339500e0ca8d54a803383c0898e50a7ff17342bd53fd8dbe4da29fdc6df27f30584189517b872645ec18653f7810a06729fac1ef05494fce9848f6aa7e3471c39953ef8eda431a85ec5fd08a924b63b688ed8e121bca42bc92d072a335c36c81110eda34ac3aa851911da42f442b815702ba072c07183b9267a185c846935f0aca190a42bc3130622167c1b488570c8523b64968cd70db20e543b687550a3234ac088863d0c6a072c0718d390772171c37f908d11d94fb636e81f706252346071865111a124b64968cd8a65b2ed429e932ca7d709f49a053e9a66613ca9f3c45d0cc618829f2c40908a14f8e82d80e7064a14440db53e18a7a41829efd0811ddd4f760fa8312a7b70edc33582c90b9e4c0a9a1c14902c2069c0d2852d019e2eb2891d33f06be4204891533b8a6a4cea162d343058a4c0a9ecc74706254f5e9af933c85530dac15453d58cba1da29e9c76f218d4cee6628d59174942f608890bd26754f465ad820d181542f649690bca79f013c26551dda70a2af2496d1dd125a4dd60889374a70b4664584531f8c061cca8eed385263e0dfc5d291dd279b4664635537d881211f2208c189082213da6a9c36906de354a98fc92d02224c7c9be82d9044634c40e553cba5d600aa9e4c16105b64eaa9bec92d02224e140e58d4b26f94f1e14593c583be0c4a9bed37d177d4c7e9c2892d263e197c9d98cd6a63f04440e58d4b271a4c7a9e1c19906be072a9e0c1dd13294efe13a83b70cbe2a0c99885cf21214ef632f80e2a72706146aa5387818e34529c2c111039624b4864c66d21914cde1b4830ca127424c60350bb918a1f841c9852f1d5e34643a1836f2175496e13c8374864b416c40e8325106d45e699b811e97d70dfc9b749438302448a497c071016524b6496892f17d60b64629837f270a4d844a183c294432c244498abc928721143f093b12126288232cc9430cb2424a5f5d319125a0dfc1e188450fc224bc510909322f20dfc98c892d07862114462892f0fc24a3c18981df1442205c5f58ba4a2b317541334beb8c5609b4146492f97d6456416c9361125d45661d982d907261ce40cf8d3103064e1c84683750416172c1af864b04ee441c072810903de0c3432c815702ba258401550bb818e188c1534beba1da0ee45f580e5037a065498c839306fe0f0c42287e1118a4a3c8ac836f06212fae1dc8111125a42ec162864b26321ce4173832f06fe496c6038beb090e0f0c42387c90f52047c33f8085011617549c98b20a4b724b485d864b24b54eee9b99074a4b74c641bf83c31086211440e87e1118a0ae41359158a1770ee439c930301c64d0c3c887250e424eec98183b9268642ea8acc39306fe496c8ac53bb83de09949dcc19b062524b632e892c8cb30e7c15d86590fa14ede36e85f10e654ed60fd86dd062524b649693b505b2314c9c2936106fe0f0c42293b10fc24eba9d8c843108a416c3f093b0a70b0b64698818304160d7c07293b7270a2da29dbd2b917494ed64968739270e43b29d9c775000d4e1e1c983b305b2067c9818183211a1c2438c871306be441c0f790a1061a055c0ae816126be15943745085a10a1fc2496c92d270d4ec69d8931d23422ed29d8d1a115794ebe8d08b68a75b46845c253ab82f649929afc10926bd4ea60b8853d274f0ef482e81b4a71720a440e820d069a4e2a928c1ef04c124b649690eca3ff22f4265492da606038c3ba8c0926320dfc1e18845118a1bd4297874318b60dfc1e193a704de09c41ae81d30c46211446287e1108620a4141866f06fe14bc83681a71a321adc2c38149019a47fc316938d11420cb4928832b00d204dc4968792a74f0dfc1e18393108a210c39a8eaf05a620da9d2d28b1a9d4e8e1d381b6a7432e4c8ecd1991939042e08591d8a73f068416d9076a73b0c349cdc6b702924e66297838b22ee069a9cbc2dd0d5242829a9c10726a54e560fc815d06254e4e0f78264a72339149588f4ea34f039c1d3853d036e469c3f6537b865e321298ec0e7074e48b2883cd310306441c11b526ba56249aa8bbd08f20d90d6640c87e4865f4dec616835922ee072c98e93191a4a0dfc90883c3108620a440e8775271a197498186f516922fc462d820d24a20cbc1ae816705664e3e072835ea63b4c641bf931ca71b2d641a68c6ca71749441ae82b2a71307e489e536ba5224dac2bd5387a70a2e928bbc37f22ee4d849c3931da63a0f0a9c3c2d9125f0dfc497537f80fe08da8bbd37f07660b64698818306be0d0c03d8719046e18048bb9382a5730e7c3e8826d2572210a9c2c52f20ae2fc29c1cc09177e14bc82b53818dd20c429bfc5fd0eea1c24398537b86b230b49ba81cb0cbe0edc1bf930326f62e948ee8c5aa6fb0dfc8ee8c6ca6f709d484885cf2422) (q (ReplayFast.packedGroup 6 0x19860868661059553462b885690e3d07fe0ff8312a99f173c38f42bf8eb60afaa66c27b2555532e0ed81d9059152c608594b09197232c39f54c99f323c3c1448e00a98f0c344b08204a987089c16554b5a96a514a15fc2bf06814c063339300a96b530ca5a8cfaa98b164c30394bb8ad21902a5ad4b52976466466a54c3863a0eac1c69386a96b0e34a5a54c1821a3554a5fd44d00fe0b1aa58c2cb25d608b4015548980960134189544d859a0b1c2e582389c830e5436c8e40a867033c5d2461f8182187a9e2c3b90ed60d7c277847c9af352246bc8113022e381279bc4231e6d4d0e06f8e0ea4ab0dec1e150e5a0b620740d882b302ce082c19f49e388f611f422e92549363278c4f3802a92c30c342d1831092270c3c2cf894690af0984134807521a90c764d8839512260c74a19885712c20e1c067826d21ca4f14169944d0eb2188c148881b10321f9c96f850f26860e7c408544d84da033c1c381110a46415c06f8d1126852586a19896090af215ca19c9b10ee60c745f889b1072a244c87f87530c462e941c380cf04da52fc1acc35905214f760ae93dc936350cc4d85295842a084c94a50e5870e1f7c40a81a521ca0a2a9e2c387061e0c440ef814927894f5e067826d05154f16a5881a4a1cb05249e249b192260c748728ca117c22e4c39a83892342033c13687df0fca206414581df062605740ab9343061e0d844d849b383064f8a4d8c9b1136604449eb53e38e120d0a9a1c2d305b220dc1d18c48a1cb0c74a549093071a244c0e091dd074e52ec1c3826d21ca4d0c16c93e318de4e16a5b9384a127424c60553c78bfa1cca9a1c0cf070e0c743ef881526864f1a872c0cf070e0c74187831103be52c49a149139226514a42bc85717c1258618e885717252456839906c9227070487294bb12c251344898915297951363b983ad04da1b94073944d0fbe52faa26c3a7103a513415c54bf9ab233124b0c95d12c252f63b994852165501e3f09406a9770c745d254b985b2314a449c26d019e46843ef87e520b6206498e889319e152de1c48735074e039c13680cf23421f7c3f283251032224c63550e58d6e43948bb8cd8a1cb1adc18e8bc121ca41b446687e7280d45de8bb91a0a96b0eb43be83cca967082c12f54b186b20a2a9e6d3cd170952be0ca830ca95b09347ab52078fd2481a8eed1dd161952ae067945ea94b0ea4a5254a9875a5292140c28106e9485e061845d242d529e0678bc0a94b1df49ea53af98162da49d7828f819e1f9440c828ea8f716fca3d54858cc652129ebd3d70395413e8278120a947451c007913ca93342bc23f5263a9323c5c9318da6a9335264124824f1df94a5e0c39296a94334e407185c727bd527e0898d9e863b0c74a29549d8336097a922d2450799526e6d68f5d04823c82a4ccd890486364aa4bcef52432013c15054958ee60f32a23c39303f2511aa49cf4f05623e6a18ec3ad063a1dcc1c983cca9231da43b3866325fd521633492e690ff13dc03a887e863b0c741d683b921d9520e1c59074a8eb102c23e5451895a1c04366934aa88b4a449a0857a8f631ec43cd50bf83323b7218ed0bf29060c74a229451063a09d4a2dc66d23a2173c9985451863a50063369090a70f1de41e6535b88ea13da958c2d9067d4a3e88083749a2b0e2c2978d14a40f233c3a2519ba80236b26f1c0db05410c76a19811128ea0c748cd8de30456072c1c982d9033e496c85081ef286626c44d9928f030609a4a4283429bc751d408881cb286651d418e919b03de4a3c6f1519b8222516c90381cb26b60b6411b85cf2335481e5f08b37046a08cc95885c500fe393407381bd15c90c76a199475063a481c624537b8332097a903c111240e072a18ec31d03de097c947c1ef217e0e4c0cd938706190c76a3a8111039650cca3a8b3717c2083418e8f5c98f74d7c0de431da17e50cc59b820d1e9e0e2c64f83a30e6a0b9c9478c7b1d820c7419188371eb609aca284c7b822206646c9808b26f631eaa28d433166e3d3c4d889b307261c943908f57272a0944a288d929c97495c38f4de384d217149ad90d49af335e46f181191c95523e28b847ea91b1a44342847ca917039c57b4e4d9af23934722545ba61201d416c945aa6b701ec9ad54899af235cc08a8da4a90f1ba41874e4d84a23932a42c6a90b2a15eaa41c1ef07260e2c9c390a1061a1adc0a4906d211e41d29c3c52f07160dbc69190830c464e1aa40c5e90af54a3e297838b07261f7c46190751a324a3c3a18149018e0c44311836f054d51fe3bc8c6ca8fb4464303947b8b821daaa3cd101228e0a9aa3bc16728ad51d61c99473879a1de466b5471864e3b32a37c75b09ed51b62048476a8d70dbc150541fa83e3672a34d0d70a0e0d7aa33c607223217043b2546580e202cc008810ea8c712cc29054618c9642caa2fcd19209e046aa2ec4bb1a7d2c7e68b8b1f0ed1516e11b85cf03320d0aa2cc2792681515e0a4819ca1874d7c0de847b0302430aa2acf6b1b3a092c7865453a8663212a28c19f033206f49af82db06e9513e3848340a89b192c3b4544b8c060992a24c0c722f542ee1c590baa88f010c150544582224d9c83c544380f24402a20cf5d25623942a1fc0751d7950f616682c70b9650ee03a8238a7e74fcc6dc50bfa87650cc85f8cfaa87750cc65083932873) (ReplayFast.packedGroup 6 0x84e32c8893157a27fc5c283a5063a2dec5b4821329522e4c8439111108a4ec4963911684272da408881cb177a2efc1d68abd01ce0c745bd8b8505aa0e944a28941071614bc39a877928c20b3c9968bb50fda1fc43f987e1118a203c4108d1920ea09bc13882b7019a052c10a82130f42128c35d86b910c9128e3a2862910ca1bdc25186a693ff1964088912b112627fc5c94a218366059c9608d650eb64dda4ffc89314422efa449c659112604448954893a3421f7c82d8659112627fca548ae51892481464a92c7193d27fe8ec9093107e27fc8635093a70a424a449c65911265294a138c9e91274e8451089ff21f6224c863909294430ecc38490f6912746843f28819019e09b44498a208cb3196466c48158d6253ea32cc1c1102a439432c51af84da0e7c159880f04160b4c69850e5863a5074620941d177e4394a0e91af193e0d2463651afa83a0ee464f818306be0394a55808527064b8c9de50e5a83a43945c9911726d943968d087e1108a0f1464f5087970a0d245c94e4d8eea50c26a3c38b288132fe16f8d648cb3070440a935924de196465f852f274246bc1e24cbfa7420d249e6461f873a357a160c2c10c3d19661d881830e120d7c3b592c1068a03949d0864b041619621aec7df0fca20dc40c835c9827011c104435d86ba0ba4145483f8ef2431a3d2c14b029e1e9239fc83f119e1cfa4ffc77d26b1209e3848d46902b044441388150395209e1088b5b0a5e2c5496f87e1108a1f9440c87df019e1cd418e8b290706070459b937116420e7c13683bd255a0a2a40ac007169116962cf8814845b08b41634007800e33621adc6cb2271001e413835b296a209c1e5835b000e08441d4877919ee0c742d2838b0a5e09d44ff8743211a0dd446682e10fce3464063908b0542167c103801726020b248ce91d08b4b22ac3e38275063a188c84582a3018e013410385990b4a304ca2f811d010a022c24086770ce6393465f844f08ea3f2a609c0e5180f19b498b495f8336051a376ce0f0dda3c82413d0c7000d2056023820686b7001c15dc77d218d0ade15d835b056d2046387818b09a6470427b40078382001a288c6070b2a133a003cc1304220ea418e9407000e310c6058bc1161a0e0c413826d01ce0e9c40a881921ca416c16981b70a222042003d4b5180e0ea41e6836321f6001c8ee8893177d001e384895f000d301e5b490870c56301aa03c21107520e3ca3953d78b320a92609d4a50421257e1a083430b96061c11b482783c24f5a3d8c18b22e908461088b48851f165c2674211904e0a3c08881cb04220d941b094c08db71b6c36593008c2b1654378428f904e08441e590c684233364413831d051e0e6408881cb06ee0a0c62d8c130a5e1cd418e94ef05aa50647a781d1042208344af8be126320ef44218845106e1f8446290751a321d0c0a5814f019218543d84c13863a51fc6095401a0ea3cbc17d906ca75f1b6c399428f904e0c741c7828f188631bc1a594f6851f209c1c783cb06c23e8418e93d503820a3c1a58bcd16f652dc56948279692209c66c53ad870614b40a981a6904f209c62d5309a9b2211488bc7e12801232629781531191209e9d6811103964c2441393af063a53bc08881cb0a5e0e2c88b93a129b246bea038844a22f46bc16a838b0e6a50ac3ba826b193e0e7488b94d88cc3355486b8660a9fb2114a6c51af87160c7460c8b7b235e5362455c38b0a5e1f8446288aaa75b4c2418e83ab29fa310c637834b275a53de6218bc1294e0784a7b54fd904e4c243be945b296b1de49ac545b87564eb613a93aca40b0e949025401a3422efa9d6d45b280122ae68c88ab0e854c2666c93ad0e6a0c74a77930918262f6462483850a5e4c641e09057108621145c287e1118a41d468c906d0e864e4617980c70c4620dc13582a6a6130c74a77811117e208349c88f4f01ca4c2411994e7293f006400780daa8ff0c74a778c19179a4c641bf83c1041a21149c88f4f0fc20394984949f1a314eb662d8827275a0f243bc8c09041a3d3c95b92690ed54eb6a3f831d06961de4620482796920c749d694ef104e4fce08894b4904f4eb408881cb104e4ebe13a83b529814eb6a708826a4df0c74937428f863a304c6358b85275a18ac0f0828ea4df2dec8cc8c3e904f209c62d5087863a4ebc5e6482797e20834937831d29de3daca778235046617142af800f040e3cbc9f9824f1ff11f8e02a908685fb1f8c41382fca75f2da40f093aea4df49bc62d54418fc2231483a82f920d949bea208fa0865b05c429e832d24de06d2a7dc01305c9510618e834b03822f34569820d063a2f340739440a9f3078479754f79e1e1bb470054f58b2a1baaa79c37f122b24541de54f19f4253bea778c13069e3122a77c34b069a306284cc34f1f410bfe84c82fea9db1b6c2bd52078a5e0e2c9038d18a9d70a9c151804d22fd1b1e011801501b51b0e026804b0619154636385510d8553a61bd828ca9cf3804a4fd49f1c89514e23f8409093d0c7618e9452a9cb0c44028830e9bdb37f418f8deca96b037ca198e12863b0c74a5a94e38ee6431aa70c3ab0799537e1ca86e50a6a1d62a6ec19b29b7531c023830ca933210c6a8905b26590b46a4c82d0a65715b42e3932b005536761238d9ca9b30e741de54d78b32165418954d5a1960c4aa69c4092845))))) (q (q (q (ReplayFast.packedGroup 6 0xc7493794f0a6470ee411c9323267d50ce12182411f2e367c8e487230332066c7c98f9d1d9a39fc26e82fb187549be003811124de072a950cdfd1ae60924703526fa862001c08880dd063a50cc06f8e01190a0d3c6204007875a001c376c3910799050e0a19410800f044400381cb28820c7406e926f19f22f043768c42a4df2e94a20821101ba50c493792a119ed510611e80dca85707d4052825ea8231ac4172432d85aa0e94196400781ba08f400354078a6a1322378c59b0de14e4617a8f20997f05f465f52a78dbe480a950c1e12541479e8f391a2977b4d8c0da473f96ae07845de46ed83c24a9c376862b294d0a161c0828505ee0ba439f42ff85aa0bfa9c7c3910bb94e1e1588f5ca693210c92a5343979a0d245ec531986f20f0a984c4ad0a41456638084ad09e1446e2e6911aa10f09b41c0880e90af157c2cf8856a0eb514c23d4f378d7a3ffa178c817101e0bc4146429b99b24d2466a40dda61204440e580dd21920a6a69dc3970d921d52610d05d29b126ce8468397145113961cb837485372d24984811103960c7414d8c2c865f02140cc938f023d0a6e197829b0eea335a14dd309065e03749a1839706ee1e444d99419190a4c641e18843108a211c3f094110f923d3c69d829b26063e7c2728c0b18de0b54a0344e59e9e03741bb938720ea052c610835f1d9a13949c84c2183760664a73429b872e1e447a781d10eb61c1c3928c211f36099c7cb829b0b6e02c40cd8199068e380473f8ecd1f260324066814b00d23cda61acd470f8d30863ad87070e421c9413280850162066c0cc834706be039408f848108ee146c28b84cd186926ce1b0836313650cbe06e9343072e0ddc1b09309063a04448438c1918860cbca209419063a2f3460c839f1a4a0c746108c190ed2192c61f848707863f1c42387a912f619fc0cc9158a10f03749849343190a0e5c1bb9087263250aa9c8c4751f254e1e063829b04be02140cc938f28bd421ea189087073e30229b9c1f304c14d0e984811103964e1c06e831d185a2fc49c8882b27224d0c29a8c3506fa4dca9c8cbf1073e0df41e1939119b1501ea0382af106d510618e943118814e4639a8845118a1f844218d1920ea41b49c8918ca8570f0c4228fa128230d246a38c6ea81b17fc133508786fa0f0c7d0908710890bfe1c182fea80f3d3c7228f9f037651c29f9c5a123b50bfe17f93aca79b008c00e810ea7630ecc99686630ed54e8631a863d25fd4d0e1dc819f211a4d0c3ab5373873e4dca9c3d30919094e163839174a7071c243b5537783060d129b6c77326b30e3c1e653438c6a528299dc623054949061d19240a65b15ec97f86690ed54c2698480dca62f082c32582b6a6130e3c9718cd6a5f31c6c8ba52e3875a4e1a956c8ab10891ace35984af05c947761a494d898db18eca7587528427327c1098c6ca3b30b841a051cf84460ebc84851af9b5a383c08c8fc6a22f0b8c1ba51118042004c06d50f781621142872c37d078542c631186b70e89424e2048454a11f483427950879a8e33ea837c34918dd37ae9d6908f225135961e18d1f901a4eb261ad3ad1989304e0f880a504d1212e6a3884a93ff075c0ec826092f711b40de49799a8e505a2eec5350bb90bfe0a982fe928b010c06d489385be0d0a109c3491881037606e821310571db466b42878162067208dc287106d037608d80dd190a0c746168c5b06924fca40dc2611826099a06ec11b0222072c9b880dc9033060c1af411b84261dcc08d47aba1620f9a08dc0dd04260e44a7040dd974a0374088811b03951bde36a87508cb30ecca06411b863a30b45f880dd04261dcc1d687690c96522c08d83a715ed037606e8ba485df1b5c39942918dae1d4206ec0dd04260a2e3b78d24823709b408d91ce81bb0704109831d01ba2ca461f831d179a25e44bd8c1907720a2ca0c8c410eda038c69c864b0dfe0a44072835f03322c7c2fc8266852309b41cf80cf070e0c7437b82b91ab24cec40f8c35102e1b5c14886230ea10a2e1cf838703060d7c07286f725be143c1e18843108a20748d740dd8382084c06e8be105160d246048bd905d71db4a18428b9f421db4604411b819e1f8432c850f25bd037613680cf070e0704088821305de1db4175839f07462cdc64e8c4901ba060c1af80e50dee06940a482f50516206c3d593f702351bde13680cf070e1f7c3f2881d0f92206408e811b05160a44339808503be52cc15b40dd9c02060c1af80dd06bb010c025819c85d709b406783870772044444982eb0fca1f8440c884505160f0c17a8b370dee0d7499e42eb819e0e1c96f81a50a1e0baa1aec26d0fbe0d7440e882b1a21224e13683871a76196442283c3193d20ae07280dd0566013402194b285df0bbc1cf8c8485df34e437a80e30c9609b4067838705de4b7c0d2850f0cb2207c4158845057203941af816703060bac1de906f18910bbe13683b90fbe1f9440e881928220a2c37b82f505de34ec41b42eb85ea0bac6f5828a8def39fc68f835c8d4f04449a1435d87020d7232cc3870fc2205c40781a509470bbc14542138426336215fc2231a7a0b2c1b782be8577210c6af42158c06099a109c31d0716224c5bd89ff170a084c10a82bb1726421c97c9308842b084c32c8893157a27fc5c283a5071608545c99499078508564498bbf107e) (ReplayFast.packedGroup 6 0xc52a99c045269d54bea448d1d01c1549687580f701f639c409281272a4a159c2cc8c050056055ca6b55258c1615aca3d86e906d20d841b582a7128d541e602802aa2470b1432e84970bce17cc8919506aa072ba4a818ab2aa0f03fc07d80fd024e11dc28d9047046e39c42288ef5002a15ec8ec95070e224572a83c4511dea004c0c99524a3b30ecc38991d8a24710243ba8471058a03fc07d85e7046e03f4072853f0ede14dc32e877d024a001490686af0ed60e6c58bd11b06fa2c5a357c7750cba1d7435794f1096605f49584c0582ba015a58bd50707850b163ba877d0ede0b143488b17091e301415e50f5aa5e42ba602c53f0a6e19740cf83b926064cf41af91cd030a060c23f931308be42e418981d722464f7432e930306be066486b8d9316992c5e16284670a7e1dbc29b94ed0d221a3c24784810efa1dd432e81cb037643d4981810d2102148458b89ff28260674052935f05b612bc9c0837706ca4d04a9983130d6e5414a8a832f0f8e1f244628847110e1d041e18543073e14e4602553386ee1df429f89ff03964c0c3b794ed0eea07dc97f95052a2a0cbc3e48847110e0f0c2a1839f073a14e45eb4b178a7e072c08181bb162e53ee4a291a303392c5e29f81cb260614dc84083b9162e0e4c153908d06de504c9c04b178a7e072c981810d02123af4a7695332a0a2a440e583b9037603949588b17010a45e445c94fa962f039493188b9162d54ce29f85372102075ca09952b29a954c603b80470165434686881b4aa5b486418942c58cba0b1429f876f0a6e1df43ba952d039554bea12907aaa5b11ec22f851f08fa0ee4981835f0b9a06640c184ef0e3e15e43549123291235e4a8a552b808e24ba71dc2d91c75539e98990b8a9ab06ec0ce541382ba055c9af53118726013c0299310a72f29ec5498a5b073e54329b5c65d284a0ecc20b87190ed53d5e1be81a89b274dac7a78f5704a2364a9b5d36b1b4e091c6cf536b849209147cb511ba9ce3262162c77d058a0af2883c07d0b9a00142748416909b055c0ae810a858b14fc3b785370cba39c40cf83b926060b141c9908d109a1c5c38884e92522411c34b857b0b32165489f82a50546012ca09484d8772067c1628393211a4dac883810902061974981853f0ede14dc738877529a24c4c88d84770a360ee40cf8393211a4c0c3ba81bb272e1a5c426939500560b6ca6a5397a62651ec38f93970c150b169b59107021a197498181090206067c29f876f0a6e39c43ba82c5030a13a49f455018af61ba40eb831289d313a490642c587720b1498194d12626191c34b947b0c161c7c2bc82dd0d5e50ac015894329ab055c0a3536b8cba4c0c1dc819f220e39c429f94d507264234a8084090e2e1c44823936aaa030ee40cf8393211a1974981876f0a6e39c43ba94d12626446c1c9876f0eea19749819313077206eca95871f28f6540477a844eaa570b74a92819b2701446e238911aa9ab1974a6a84092a5351b428d9527830a13caa6ad1070cba4c0c0cf853f0ede14dc3ba94d12626191c34b85e70e3e1abc9068775260653443b793130c8e1a5c2f3871f0d5206eca6a4ded9bda3802a6ad52503365352a92c451033a057477a51078efa441c15e552380f201ec9585107821a19741d9876b0e320b64a128e710376441c95881d92a4641ec82392ff0bea07dc34b8269109a4ee2a91c3b3021a19743b5871905b2441c05895098c02542413455219206543448d551f8a4e2bf2a8ec527281d546e2938c8aaa33498c5a6532f8ed64c549975517890a32c24cac99506e9542e1db91d12a160b32542ca85152d545629f8a6eaa2714ec2a155118ad6157c374548783ae0774a43550f8a2e11da63acd4918e954361bf9345281d542e1b79380a90f15e42b39486aa13486422b55079086416c57d853b036d418629d9060aa03029ca8055059922140463f5503869a2b82a80d4f108e211528e2d1c5036d53fe29d81b2a9f72c5c1a68b86a9ef12145f354f1891e51b49978476a9df1eb41e254ed8a4e14946655409874206dc82d9408a9cf13ec64854c18a3611fa9c0c3110d524e02a5bc1bb26be0b6c932538192c24e02a5ac485195d45e68bc83c4a96711fc23d848f2399529e2bb856d0e3d52969d6919124090abe1d382ae8d971b2ca7654a188f614842549300a93314d481087510eae43bc1b086690ed10a4629a8290a91718ac954547383c23c8299dc53521de1d528c6c38b0fc2231468c918d018e4cea157d05b105220dc0d882af065151a60038a8ca8670fd4267441da79a10742bd532380fe435285fc31f217d41be2439013085e374a594c37920c10f8e00d83e2902b53bc5988b2906922cda19bc46d1f8d08468378c42828719dc7e340dd866e050a003c111102a072c06e823d1a72038c1dc800728d208424d9d17f040e167c3a94561808644f2108cf5d1f4208f411f82471e42519c7e7400781c634e42e383b9033e037411e8815063a001c167943129de4c8c1088739072e51844d985611e9e50cc7874211a862037411e82108ac31584a3988e0a8ff0e3ca1c54678b32519a40ac3ad26b2001a2b0c56124b62054103401b8042006c087441d883a00940875473802e081aa38c2e506e9518631e945f8daa1d4aa29c26104be02c4302544185ee0bd4745526f86c21d52003c0dd000e)) (q (ReplayFast.packedGroup 6 0x2ce60b08f3d033a133c8e686b70ed60e6c47ecd9325262ce2094c55f0251179e07e865d058a125c07b80fb1ce205043ba85e708ee146c28b86610c1651ec1b483610616058418645e78b86465430585670dce133c0b18f4481fb0b1424b926b01fa06ce056845481fb179c0a0865d058a125c93584770cc21a2c3b785290a3e145c28d904701fe42dc07e80e51ce21df43ba812502c2133435b86d30af6075c0ee82a5264e50948ae84f30eba059c90b837711fa14ec0d987ed20b623144218741126631d44de48fd83ae0a94a8194c911f94c9e99f871f0ed60e6c29495210a764c9c0db533f83ba0ecc19f81670a524cfc9a78ae8a4d70b14093926aa273075c89c86d3252149ae2058471058a03dc07d865d092e39c40a0926b08ae0fa41f593970c4600042609355024a50541028312a82b0e4ca0a91398c4600040eb899525220da43ae9138a72f197424b8696a6ab130c25f920ca4d7050416287750ede1df48ca80ff01fa03940b0819d02ce058426786b7267e49aa9a7d521073e23fa99fd4ff264f416c4218c89261f0df4965c3a1078549ae2948ae906fa49ac42283c3073e2b2a935c8c5281e2bf2162c77d0a7e0b140e551ffa1ae0b2a185cec50615448e8ff84cca22f1b9c187510786d244e285bc07b224541c679e830b89960c2c2644f4582b600aa75ec45707d2191a330c5170a361b9c2cb84c886130044007810e858b05043ba865d07724c0c184848f0d221984162933d267e0d7c75e8199239a11fc28d851709963b14a8c42c58cba4c0c184866102123af4235848f02820b144978f4502c6133c35b83b90ede1df43ba81bb2562495c83885d389fe3342184c65d26060ee40a08775061211ec23e933d06be146c28b84b38b9a13bc0c184cd0da61c7a184c65d1ce20ee40a084b3220e24bc02485d3061211da2e9c1410966441ca95892f02c60c4c36986e70d6e012400a865d0eea1df4084810d224639c4981819f0ede17349b585d30af6148c88b8365216d445e18986b70ede1df432e830d06de42de9a085410f4e3e9421690b68f4f12149cb45418a823c547ca8fa51d0a3d5411f87a68613145c28d819f099613240b1815b061242349af5107858a0502838c541220e31fc1be9070a20f149c6585071a0e2441c8708539197915062a08cb118ee441e838950ca1eb145c28d84ca896712cc0a050a182c2132a725c39306212c5e1898311072608120a2c39302891abe1c9930e89671974084810d224639c498183b90eea06ec0b082c5014e52dc95885790ade53c42388e4a858b0584a6a4141858a1dbc3ba81410d5e12cc32e849708f6117c23e8e71015604cc18281d901062c5c44a83b725960d94a854a738a023322259c65d058a125c357814108f6117c22e851f0a3611f4738876f0eea29cc03b90f50d2e027c850839300ee1dbc3ba8199033612cca43876b00560da40a350a18c8e159c2cf859b214143d603b85c30c16159c2cc8595214354cc1894a7382821abc32e82c5092e11f487a847b08be1dd409990a10d2e29cca8c44b38c721dbc3ba875d0b9a12ca850c68b0b86182c2cc85952a5d1abe1628497015a050409980c70cba1abc3b5839b08fa10243b794ed0efa1dd488d837d20a7414c1e146af8eba0b14056849702821dbc3ba81330cba11f4204840d28ea11ec22f845d0a3e39c4850871f0af21aa43578b17062542868508195162e076495850a185b21c4c9c09501072617cc99380e0962f012c9a74895a6d64312182d42b24fe03820a0c2c5024e1974182876b07660e6c93582c5028203f407284971ce21dbc3be87750a7e225423b851b09e22c5a44ac36d01f603fc29b8497241a431444a868b04cd22561b583610d2e4d042f485f520a212b4a43857a860b1d7493582c5028203dc07d853f0ede14dc32e84971ce21df43ba83050c461a2c00085d3208e445c0938268860b049c24b865d0d2e17d42f480fb01fe14fc29b8e71060a22548509047220e1c442bd81d704bd441e07e80e52a0a2bec1d08b16a143049488343058bea42e42f4865d1ce20b649b58713214211dc82395010a3e485c97f8305266b076412f526b858a125c0a080af2a11448e9358ebd07661daa88bc1d70b3e265432345d3a6d6174a357c579009a03840158393052a445a2e9d20d0b9a13a499a4141858a125c32e91230d2e1abc84d8623000203dc07d80ff1ce21dbc3ba8125024e050482393550c8e0e4c0a2926b0ba54d562b3859f0b36301401581570625174e32e82c5092e1dd43b780fb01ee448c3578125024e050423b851b208e1a5c31180011ce2191c1c994970ad615bc2e986e90eba26549aa82a0932b0e4c14b81f91329525e1c9862300021dbca76877d0eea12cc1b5839b0eba0a840eb929126961adca828d93252754345ae44b387261dac84690b925224c5414b9354828b0ecc8469292828314fc32e86972136188c00085371ce24834883876b06d20d841b58141082e12bc0a285670b3e541a0a2d49703ae15d41508646828315ac20984b3028205140ce5497882e12b494886e912251abe16291230a7e1aba985c59d26151abe24b80ff0ede14dc09384550cba1a5c31180010ede11c48e08409241a1abc3b5836106d6115c2ce8ef5292e004c32385710965448e162865d092e1dbc3ba868b22465492a9ac36906c2) (q (ReplayFast.packedGroup 6 0x10947ef824b1e615336a668d91047e36e2a66d4551b8641ec20d8dc899c332d40e48aa109fe1c1c67051f783922a8254ac1c515293ca628d851709912a5681a8b470bf2164c2f885990bee1c8c39293b923ee30dc9228a95175e3ca40f080cf1bf5489e547848519592a860038aa0a3ef165c7b3c7230336133a794d1f7244d3c1e1c6905d079936d67838d8d1b6a08fc6cc4f079e52092c1228f069e533ca41208f66a96f092c78c5497808208fca4b8f8f1c531ff425b8e2907cd525e0f6823f05ee3e3aa40d3eb1ef608fc7f754758336377aa34c041096e0bdc88a54619e72092c7f150358b2e17c42cc85f70afa1c8c39290350c5607240e2849f28d25054a22cf15202640dca148041096e445688a83e6a8533c5481b82f71fed40d62f885f7038a40d40e4849ea06b1c942fb85930be207140e49469206a50562448483150108de03a82369f1b3fec7a4823f1f194ffe83d93fd8e1e42ba8fac4b723e92d1e2fc85f7168d49161c79244a7eb0dac1e650a7a14e0f9a5a3c1c916762d2427f8707168d44be8978550a7d73d0420d8f38a7970e443a9510986f218ac88453ab8a6241928ead2f323aa18fa9d1d483232206d2901c2d92405354e16e93011aa549de1bf862b24ee49529c7c785271d4e5e3c08290a71319a423b53558706069a911c2350466157c91142038402080c007855f04712e5e1be8b96a69f0e5ca30533f82b24eaa2f1c03d0bc54cf608294cca66f199c9f552f186e600043118367054d3ae60198f1490474bc475c431b90460c6a690d4cb1a4103b603180ec953b149c54e51e986fa47a299ac387035146e60c591b8a66705849fe533186c20d0a5cbc387172d32f66718cbd09f632da671c4ff0a02338a4e5d2f7139613ec4e4532f83f20c32993c1f918094c4600c800f01c14bde27f8501140547a68f481a8932b055c4ca48f98b8223e295ccda11ea209147c852b18b423bd2927c7e11a32031c1c9924f054d4a4e07393a2a4d722142a152178102105a8fbc019001e0362868d0d10a85326e64984fb193545961d09254a273435c278492584fe1882490c9210a022492185c30b07e544c62bd82792889448e2af8416a1eb146c28b84cca1430df4717c3c31c5e21127e2cf951b4a3d547e288891f8541761b48361061d2c1e0eb8b069d7b0e4c1519389054d32ee1b782d926612e5e1c58b9682b7004c16d815b298d051606d81f9028931d631d94de917314a445c4b0783b60a8a4d6c525190126562578c7492cf0e7c92a48fd83164ac247cd33309f1236676283f10f3216841894895a1361a5a3e3cf951b4a09147aa47a78bd24352330c5950b320c3a2a0c59707ed130e2938525192512ae82e9254861701549884305960213ec583426385b6064a0a2c2a3009650a20a0c39525ce1d6207ec14101fa098c25580ab0cba125c23d845f08ba11f497b8133028a0c2c182832f0985051632e849708f6117423e92f70ede180434b84571d7a4a1c0a244ab89561df4131853f278512ae32e826301fa0504255848f0d220584197826704d207d476284c321ea11fa261c1610cba4bdc041907b112a129c63a83b7279512ce1be92fa8957197413181410efa1dd429f847b08fa146c28b81cb07724c0c99e84b306bd0c56067893a86170cbc0fa93dd04d21b9c369948084c70c5407b80fb01fe049c3b7814101fa098c24b865d1ce205842558477208e146c28b830b099a132c13486e70da617a432344ab865e058444a942b04ce00ac82884ab18e9098e32e84971ce202bc300845708aa1a5c1f581451e8a00ac97a826702fa43120a2c623000207bc0a290c504c50cbe0eb9334862b03f42618691062a02ec06d894503ea09a218ac76f098611ac348868f090203f40a0877d0eea19749fa8314810f14ec04343158a52039429f81cb03764c0c08693c902c24bd492b89ff014a4d7c1eb89a5294e133c18a86b704160df429f81cb0a820cbc52988d9257223e22a0c7c70f922314423940f07860e7c4b344c38986197407e81410ede1df43ba85408c8f0fd400a857a8a8339c429f81cb0376067c1dc810d0206058497a8945014a52dc0eb81dd0af207642b3856f062634c435783f50d6e07640eb85290a821e9c2f3c3c71c09130e07e81410efa14fc0e581bb01624bd2206c4ff19750b1690289ac81fb1974162849701fa11ec28b851b08fa05043ba840d09861a5c0b09123099647dc09944c38b861984305440d8eea1dbc0a082c501fa197424b847b08be117428b851b08fa39c4a3a840d09861a5c97986472272197424b847b0a3e11f428d85170812130c34b845d25e6191c7388145072602b40b0813305324cdc99744c3a32a428218ac2d902530ecc19f40fd8ede19741628497025211dc0a080fd0a36145c82385e70d2e4bcc323830b072604941508161285104a61628125058a049c16284970cba179c34b87750efa1dbc0a080fd1ce204a431c86330726058426182a106de0dac0ed83150ed61b4c9ff44c382820b143be849702c219743ba876f01fa179c07d86971ce203dc3118001025214a407f90b703ae2654762839b099e1adc47e41298c46000423880ff216e03dc07d8e710252105c860812709853d162b385750c8d2ce62cf9228898704a420b84a70a52058459c8c7506261b9c261864700ae459263ac2db2261) (ReplayFast.packedGroup 6 0x3f8c80d8f391dda06b47ba41e59e4201040f481eb1c1e2264a1441e38b8217e407991c90e1e50ec2fb91cd0076166439187251eba3b747d08f211fb606b618f82f706a104f63628555231104ee020920881e700ec04881e50bf2165c2c985990bee15f4391872501e604ec09e8ddf1b2236e402084b705ee44bc904413d8e4a1c8c2be85f70b32165c2fc81e5012200ec2c980f31b8604ee212842f1e72406c7f1803305ee07ac8f087f70ff60c6483388b30d82155480491cd215e3dd48c48eec81e703cc6ee842f203103ce0798425085e3f8c804901b1e7247340198eed23c20c6418f90af1ee903ce3158d911bbe370c25b85890082429a01dc0910bf2165c2cc85f70b821c94079803b154210bc20d94cd1b221c3c11f94551b92020c11c403b8b2e1c947d681e303ca04ec31580f3012217e42cb85990bee15f439185c10e4a10a420d9445027a1c3ca1d9481292e3c348e6889908d611a43178dfb1c7a3afc0348f4b00760c7c15885b707ce4224110413d883615f48e48c3728d240aa09dc0910bf2165c2c985990b821c9480c8f8d083601d411c90290e1e4722079c1e30122165c3928fe3085e36e404887250e46164c2cb8fe3083610a41e7873503ca17e42cc85f70afa308c7fb8fef1e5e3fec7ff846b239a472444c81cf00821894315873d0e76394c77584690e1e384c1f38063016e3ff4857884f0f263dac3e08825027a04ec15880f30f2a06b20f1c3e503c62a5464541e387ca02442cc872503c615447d0834f069a2dfc5c493fb0e1e2ecc27e8bba8aa302442fc85970b26166439282a50f46154496e8f911132106c7c945518b261c8c2cc8d1d03c60f9404885970afa1c941a7834d182a1c3c61e8f211fb63eb412584b70836156427f8dad0aa21fea3d1cfad08523f1a35fcfdf085e36c22acc04103d9154686f88b30a0a154426a91c92055078e2cc87250ab23c8404885f90b2e164c2cc85f70afa1c8c39281e31f523e64a5b841b047e36a47d98f5927fa47220f1c1e303c20a2442986bf0f4610a47d647a39f861e8c7d24853a5ba092c6d08dab0f470f9c3d185508d7f1afc7c88e03047e04b40218de51ea11afe20d83e710aa22cc2a88fb711323832317cf39096e3d322acc5970e461c947ed84b71f590f960488a950b2e164c2cc87230e4a34ac148934f0ea214cc1f285590c5e1404616834f166518be614834f29f115662ac909916ed15662808ba487cb32042808c8481232a542fb8c770bf217dc59d87250e4615f42fb85990b26165c04885f9164a0d3c7ff8fe31ff63cbc611804103c20f944298855114622cc35f85590c5d2cce0f08b2d9e5612dc7914b258afa307c6958b2d16860d343848b24965b3ffc7f18f2f184601042a887a307c92c9662a8d2b182102460f28a950bf2165c2c985990bee15f43918725166631dc3848091164a2d441a68c1081231c2439285f70b32164c2cb85f9152a079463b8b55165a0d247f18ffb1e5e18ac0484b558e4a17dc54a909918ed14ae29586bd2a192cce5998c7696a33f8c7fd8f2f0c5601049834b3386260524599839d168f0dfc9dd4b338e1231320f2ca950bf217c42fb8b4703ca2cfc63e834d0e1231420f2c7250e4616642f885970bf217dc0f28b4718d24ee45508b3316aa13f45a84b338e1e2ccc6e18425201247348578eed063e3dd2634cc690e4616640f283130e4a10bc25b947498d307942fc85f10b32106c6348b51a7f62d42634c5990be22a540f28b47196a0d3463493fb18c131a639287230bee16640f2870f05b20c3c6348fba996b4fec6474b478e4a1c8c2cb8b47184750b47ff4b478be2331c2cc93fb03c91cfe3f0948283cb17c461787250e4617dc2cc85f10b26165c2fc8a950e7e2d1c68f8b3f18fa0d3c0f28f37196907961a78fff069e36dc783873b18463cbc0f28cb9099e05248fa85390f9a4132783c34f1ff5347e2f88a951a3e321a6dbcfe305ee3ce268fc7250e46164c2fb85990be2165c2fc8d1f069e3f8c7978c23083610bc0f094291fde36e444c82a5174d347e2fc85f1169530de2cb85991e724fac21791c91b211cfe6958291269e1d442998c87195a2d2c39f834f185d1cfe6db8d1f0e7e140461b4db79e563c8c25b8cc68e7f1cfc61f4d1f83c21cfc2808bae98d30d841b191cd20f60cfa613cdaf096e36da54dcd1f07792a5654d8a950e46164c39293cb168f17c466e4a9f8a62132254dca9f18d21c9439185f70b3217c42c98b47152a2a6c0e293cb03922a942418c26953f31a439287230bee16642c98b47152a2a6c0e293cb153e07245524a9f8a0213fc54c8a9f27f61c3c536834b14f131a60e48c6899c73dec20d8f7499c3106c6d14c698e4a1c8c2fb85990be2164c5a38a951536121c9e580070e121c1c67084ff19c631a49fd834b187933862f887250bee0714613c49f1fed2a6e9e592451e0e2e7ca398c26952b071439285f1206a2a5454d850123ed2a6e2fb85f1206a32b254ad035168e17e42cb85f10b3217dc3918725152a071454d4c23885232b2550d4611b852a6e67084cf02924fec0e48aa10a4e2a6c6118385034e1f8444292270a8614e465cc70719712a6e0e48aa109fe53b40458707153553b6a7694cd1b221c3c25384f3093e489c85794f0a9db473486b94ed1b22127c91394f19b2e08fc6d954ed885e)))) (q (q (ReplayFast.packedGroup 6 0xf641eb84ff0a0222247b682591e6200cc2c7920905ee506a4b9c3d707b228544b98b550d2215525aac425087210bc8014b518836108c6df4a958dae2a520f6c04103d92a561eb83dd280d28561ec8ce11529281697b8a1509fa281254ac3d71b4116a61eb89730b52106c2128d0115292cee2168dc68b5325cc1ec85a91a062a522d4c97307ae0f642d48a9587b60f7454a4a098a760e9486849858bfa113a25ec4bd13b2109e4c283d907ae2824213854b083635a2504c3d907b60f5c1ee8a0901222a562a38520930b0f641ed83d707ba261424080910a92109c29049d987ae0f644ec8a95097a2ccc2148fa296670f647d74a95897a0f5c210841b1f4925ce4b983d907ae2a546dd84211b792a56214841b1b8925ce217897293b3276401449df871e4b8a4ecca9513b212042978b33110a277a599c3d716652a7e0e981d5101d2a5625e85010051285e0738e548d3f0e9c34f49f5871a1cea25eca17152a12f44ec495987b20f7488f44bd953e12f4014491187b20f7448844bd92b214bc25e89df93be27d225eca1707ae221425e8b3a942f25644c2802913ea14bc1eb89df142e22124efc3d907ba150c29c911f13bd2d0e1ec83d70c0602c42294b3b96662762488d11f122126c61eb8fa4930b26c42a58547130926c61eb90131aba28224acc959138900a6014801f002e00944d849ed8162181a4acc9ed1676211424083d907b6279c0e489a50fa211dc336895896770f5c50bc7e1118a2ccca41906d09762762504c549210127b624083d707b2113c22889f50bfa27b2051ca090146285a504c4fb1412028e24480ad014527b64f68489015a23a250dc4fb14352cce3f088c524e2520a592c65d08ed12f63f088c5290612f48364a9f87ae0f742988a9f2736132a54fc3d707ba2a7a550c623018e345254ac4b709724e624c2c3d71ac242024b9c3d907ae10d4212900088572f4c2158e728c37185c30d82cc811b044c04648b38dca480a458c3890c56149c3a148a38e42166c3a3914c90a7214c559485d899649b426648538bae2c3a417c5cd11011f2e1c587cb23d91ff621f8ec48f3f136c724879e812f091404b47fb8b86099a218c43122dd176e2bf86710bb51e8e21f83f48f1b01d4023825701651cf62d093aa8e771e34a7046c5951e18ac54946c1a0f6118c86042af87420de416a83bd055e210a34fc48901ce1562323c3a10a764382317c3890c562a722acc53b0a4e2b722a8c3950a664a6a1f2c8450fc22314463906c83db164488a41ad807a163c0f6403983ca1c8c39284190aa208f42ff8039035a0f942ac825d04b63e147ba8f8f1e1a12dc6718041241247243fd84d521be141429f8131093d156639280391145155639d88531b910f9639280391f5a1c9401c841907ca473436043e58e4a1544217855507ca09746d645558e4a154e3918fda827b0bdc09e43e58e4a07942a884b7047a2fa417b813d1db906b611e841909021e8c048825d04b647248e684d507ca10a480d8f39035a3bb4417831f00d21f5489a91e087cb10a47ba40398aa21c9401c83e51f8e10642108553239a15522a9c97304b63dea1f2c0390aa208f420c81e500761c8c392855312e6012412e83f707ca50a481b84b5027a066477c43e580721c942a9897308420f922a9c7250072154c21a8fc68aa7216c39e413d863e0d44417813d20ce154a09ec831105e22c4833813c8aab47ec10ec0530092067201cc419043a00e442d8419239a461210ec03b07e900e690787251c1e1544392885d1eba08742a8825d0e4a155401c8f208aab08742a887250e46079411e85551fb642fc8f045558aa209745f4421d8e7a1c94391803b03ca154411e885d130a15641eb84190b8243ac1fa8ec5096a00b4029862f2412248487a858f0fee1fec3fe906711661eec36285550d3e08743234985884a3dea10ec02d00be087404682ad0222198c071830908fd217612d89848ab3377c212902a8aa31c942ac855100a6012420c885d130b36b42128fba92e725cc2128435204525ce6e984211b9118be6c884251e8102460489023085240222a8c4190e4a15449ff86c08aa315643178419008e00b439285510d81248617a82f71d591b063608fba8aa307943918725239a3f6c7ae8f211dba0c7c2a8462f8e4a228a2acc7250c5e1564451c73d085e3eb2429c42f20111e8e3d18dc30852374a3d1c435085e404a39ec7251b591cee20d84251b8518be39285590c5e1b0620d8fac81230fec21080908c5f1c943178fbb02563cb2317c7251f76156401d85c1083218240f2872307b2472479687010e1e125c36081270336071c0e284cf0c5e194c4f1462f83ae0a94189863b102a18bc4b489891bd6266a360cf2d0076472438787010ab207943918f67024e432c2e084190c12125c8e483d90336071c0e28313102a1cec36086528e77278c360c9850c5f1064490834b0a0225ca2acc03b08320fd22a8c23f23c10f9642d8fba83d308fc7ae41e58e4a3e820f1cfef08363f8a048d0130836408a01dc03b0b2e164c2cc87230e4a078c41890f101223fec7a490190276410a048c5f901e61c94391857d0b32165c048803b03c620c487881e91f5a10a40f241e9a7d63eb420d80411fde482481541e383c600ec04885970b3215f4391872527d63eb420d80411fde40ac7149208835b) (ReplayFast.packedGroup 6 0x4bf48f14297852e0a741ba4e9b8b821ac42bd4e7386460c7c7ad4e719db60c847604e53814e027401545198eaa14643b3908d11c1392686c915c9c7b4c8496f4d3b872e34ec9a787570c6a15ea48cc5c70eae185c48c474987261d242c64e3b8c2e17242bd408d80b600bc0464e298bba4e5c1b08e4f0eca195c5014e1386fe4b2a69fd4831a7e3462706c78b0bfe1a6a6fdc6a90e421c7a6dbc45d0cc611ea6a9ce3b0e3d005e00b8d528d5f005c3574db1802e44c20a0c017028136ae00b93c09ad3005ca09484d802e21326b3c0172675358600b94a09abb005ca4c46cb802e1b2a6a4c0172741250e00b89429a43005c9964d1f802e4ec268ec0172961340e00b93008db7005c36d4d01802e5212671c0172185278e00b89e28ca7005c3294b1f802e2c7a63dc01718f5338600b94bc9973005ca48410b802e042a63ec01726bd308600b93529687005c75d4b25802e4d5a468c01711a12a5600b92fe9457005c9944a27802e3482470c01711c1028600b80a09437005c9484655802e1952386c0170e1923be00b88ee941f005c8674a03802e4ba24fec01725cd27b600b92809397005c9334823802e208a4d2c017226d262e00b90ee90fb005c43e4919802e3bba2bdc0170af500ae00b802a91831c1c3b147a380921e8a213c047084d1afe02483f28b531eb48ee458d8e4e53d22c1c593097915b62e2825b287512f63458640886f018421288c087bb421c42243d9825e037a1ebc3a106fa14a4829422d89124382079c017054e0a8c05d90e8815f005c1d7827505b241e49cf81a325e21b0c01595230459028e1b78365061900a630685c101e6182200fc0170b1a001200bc0af0052028c35f8919015e00a4051801f131614ec2c183a1002e0f6429484bd07ae052482687df0fc2416c44281b70a8603944d243d7815e00a405183d7144e16a200fc0af005214ec00f80a30b060f641ee84f302ce412c82d8883086e15b424089cb0a852696240847c8d7f12f44fe86bf033e14d484046bf87b20f74a9381c30052028c4c545838d7e2692215c583085527261d987688d7f02bc01480a313921afa4ecc3ad0ed525d61d6897493a339449c38fd8939702bc2948028931f3e64a5b8da8915f507c120824f1f1515de4578565931e08fca5643d78aca15dc1eb8a2a9393005c4e2c773216526be1448fbe93571e24a70498f9e9e090c7cb4017803e005a4acc1e11be124fe2ea867e91d30df4236c39f0785005e0578029014624fc474879112b2005c4d5846d0922263a4d5c9d913a1263e01480a303960ee440c8d3921fa529a49fc0af0052028c474895908da24fc0e58c7d077214d487e898b9436283a49fc959002e12444e248e9997207040e28959090223a405780290a52028c4c588850fc21dcc1d692e126b224fa4c5c5430a7624624bac391292925664ac8017138a15b61ec83d70ad9256605780a3005124a684281b68adb15b4228492782ce28222b6c56d0aca0f641eb89ed089d24461a4837918424812486c38d07991bb62948b248147338405183ad0dda32e2051ccb9152a14a4670801712b2244450189c913560df429c8b430146249c44687ad1a920f0c4c583a128622432488ccb9152a25644e58cb9152a14a46708959168613ec4d7892912ea1f8442288851a92028c4c79431122125d61eb93ad209a25d425d84b90db2406a670c4bd0eda27f2592c37d0c8d0f6ea0a9226804b0edc964401f99721dbc95783d9003e0f6c0128b24997312f44fe4cb581fa4f52592c65d08fe2c94692810e98fb067c8404c6987720b3a592c497164931569bd833e964b0f641ed8b24987b0e5c31d8752986f0e5c9254c238c76459a60ac78921fd30461c6927c97a71b641ca831096670b641d993e2945f197434c4a2b899e1bac513c3d707ba287e29a84ca942b17f434e4a1383de0c4a502c4890a85028e4e583d907ae150c24080a308a1279e1a694d8930b07bc05940a393960f641eb8481130a028a488c53b0a7224424d8c167209516a62d48a13145e13ec4ac8a1e8b530f5c517849b8dbe477a057c437015e16a42fe849b0a661afe25e8a2e893702bc21b8499015e16a473886850a99109e12e8206815f02bc1ec801f07b6009421b848d08f2109c86381c3021d109e21b848d0d7d02be00b83d907b60f5c24a80af08f21ddc2a6812708a2109a057c5a90ada15941ec83d70c0a181c24d80af08a1232629987710a991afe2d4856d0aca0f641eb87770c0a43dc30345a987b20f5c21b8555891a113a21bc0171389109e29984bd13a1078e16a88c881230eac848401783c6108404889b103c6108c04883d71f4e005c34884190d7e3cea0f1c09107b20f5c7d14091883610a45998017084e10b420d8555083215b41ec83d707ba06640cd8fb10d22482c26784f31409005e2aa8419003e005c04885a913ce078c11e855507b20f5c50a9009085a06640cd90271dee3a8412e825b27d6338c17a8437063e193a50ac23d07b20f5c20d8423202e06640cd825b1dda3a6c6b38ce283c70f641eb81e293cf13fc26a8427140a289c54a84bd145502461ec83d7012125ce299854c91131c8407146bf8262155215fc3b3057d16a609880b28aab0f5c1ec8a1516aa16a420c856d0aca109421789730c0a182435f85550072482c803900513ce1a8411e842f084a)) (q (ReplayFast.packedGroup 6 0x75c48e8d790d8a263c46a446584ca0d84495402788ca009a6b9d2bf003a008c0e181c7021e24163bb8904804f0994013857903ae151c9fd9462923b07640eb891c9a471adc4228f2b062534360ec81d71e1e265c17d81951cfd29761a4837f250a1d024b6d36f036924c64988934923f34c446e432f833e0cba480c3a1073a2402472d483100305249d546558a4e5432197c3b9211904a6197880112a6066409488e5033226640ec891f0caa37b2490c3b703b2076c686480193fe200439387250bfe0cbc0ec81d7033606641898345132e25a43b689350aea159c0eb864112623f4c78c82f71f3120064ff8603065e08f40cd81991241154e7d081d903ae3b747ae8f211d1a01a418f82f5007a20048f085531fb924860ec89210e463e8476e8f5d1fba3a3426f91c29243075c189872d03ae079401c896d12423c824cbc99714ba39c47664a5d864e39cc7a749979f3e39cc76d41e983b2075c79081e91f410f2e1d683ca927707740eb830d02c2521a495c1dd03ae4e7418743cb83b607741e583911b550f2e1e5893a91f707640eb8f8c879723ec1e581db003a07741ba891f00090f2e1e588fb14ba247c4954931933618ac4cb492b9c1e075c1448f20923f0054011812b01b123ee52e8de31d660cbc495894b123e072447d491f9256252c00a8023123d24ae19781d903ae24ac48ed49b123924ae1c68265065e005401188fb123f24ac48f81c501b124ae0ec81d70512348a48fc1d903ae37f46b982411be123ee0ec81db126624ac0e2852f0c56235496f89310fbe416c0e088fb0a764a4c686891e9d67076c0ee8daa9bc7076c0ee83cb1b570dd40e289d4941728b4505897c9a871c941a044bd8aea159c0ec81d70aee12f47cc4d239b1232ee78782451df92a967878d9f04823d3a505c6bd141529760008a5d21192a6e4c18485132529767a283cb1fad275600a801d0046036400249a7871e263600a81db03ae008c6f149898ade159c0ec81d70aee3c3c7a78609048202b46cf495381560cba483c34907891cfe39f884484cb0724132890713f1243e1a4918d29f9241e4b7890713421ddc1d0838503ae0f0c422890b918a1f841c28d472801241e0e18906920b19746a149038f16343a346c46909ed19ee298854c84cb070c1328906858b17fc4ff426592de14cc3c181c304ca0b141d0854d092619ec1bc8a9b13a919ee2ba85670bba0a441cb8642858b07244d0426592de1e0c0ec81d7058a09941b085dd121607244818349069e240447d89b5121e13f448280b1289509960e4890306920d3c48088fb03ba07641a0833f033207640eb826514ba1c8c93a42c592de1e0c4d381c7039223b416787690c9619ec162834911ba263498e90c712a519ee46484810f0623b40e487ed0fe21f843d4898905220bbc311868d0cf50d2e1a5834f130129763c185330aea159c0ec81d704ca17fc39186430ea1269e3c185330a9a071c3c183610a661d5c2ba8567002a076c0eb802301b6124c52e42c5858a26024c4c9a706924eb44c449a7a75a269a4dac18b09a519ee2ea867b18ba0d244da4a27908a4c3a511c6d720c904a60ec81dd0251193e17a864f22091e3e38d91d08e770d8419f46c3819e247232ac0cf1295186e38286ff14064e5a2b4c34906590d5e318876906c20dac3ab85170c410c0638b876285ff0d2417f412f814a07c412f41258cbe1daa057c6e522bd021e3628a4c802f005c97883ab273e09d41c683710d8619b45134017875609d41c6908d20ee04bc00b812507560e341e680fd07560e341e680af025e0a7c189874704ea4c542cd9077024a0284180939f144e511c1ab86e90d6e188c83c863f0ad2186465d916d2416043429480e5018e474497a94d102ce51b42408087240e2bf21abc59b07560e341e687470e761c9c31f916d0ad232ea180c29f0626166c3a386170d0618fa050c2cd01420b1a092c12f015e0eac1c683cd024a0c0414f93d886030eac097907920ee09d482c8d23009a07141804125825e0eac83b838d211a09d40928017a0b207ec0268016860344f4a4f944c824b02bc097829f0626166c35b86230602031c1d5863f0c3604941ab81c906390d5e0e4920715490c0609780c7075609d41c69315211a4e7c1e687890f1e45ac32a831d2282289c09294891d7a2a9435b8623240d04be83c83ab20ee09d41c69083054207e40978dab020a51320a2c11f06ae150a097c38d04ea0a841d591690b3e4c548468d03228201ec04840af84ea0e341d580af14464bc41ba40af875609d47c79059071a0c041ba81ef03462c1c0578145066204bc16390af1d653e3e311800120f20eac13a8f8f0abe0cc41638ffb04720714a4f4dbb96a236ea7fdcf8f0b26066c8b64ff79b1209447874f8f8756188c0009077071a423402580169f1b09842bb891c9f0b126c76293fa9eeb05849d54e8387424dbc9494e5f9cbe13747414f6d8b2a42e27b3c66d22813d6e48c87669eb31c5c388857a9e9b13dc27a84691e9714542a64f498a764a4a1acc0cf06b24b8279cc37f268d3cde20484f29e631c1c3648ead0ec53cae0a4873e9e0f180c7124eefa0b6412a776c48d0a9934be299854d05221b5c9d5924724ae014c6974ec18fc22314a41907f0e813afe24688c89d7714cc3b389190ed13ab633486630af50a76019824100be) (q (ReplayFast.packedGroup 6 0xd3ca6440278796009c4c781cd07760cbc0e540278796119418a802708ca07340eb81db03b204a42bb81e90ade08f42b386070d160a8c4ea8685061a0f2c1dd908d12420ecc197834b083a25749e6898c883b0ecc2b781d90252075c2bb823d0ace181c490831503d20f2c4a5841c88cb0734479430d839a07a41e581d90252075c2bb823d0ade159c2bc81dd061a0c3c0a481610e4e1ba4303837d062a1e1c3638e2f11e107360f483cb03b204a40eb85770ace15e40ee84650d8e0df40e6830d061e05240b087270dd21e1c7178a24839b0f2c0ec812903ae15dc11e856f0ace073430580ad1e5e41920e6c1d703b60764094857703d2119434582a30d0a19bc1e581cd0e4a1c9c3c0896f069e12f47ce8f0f1f363d3c7cf858703c216dc30986a111a6223c45091ac88cb07a41e581d90252075c2bb823d0ade159c0ee86070c12262439380ad069e0d341878cb3123625a21e5c3cb038a26821e5c01500460f2c46f80db1b310f2e1e589a707960c544de8465062a0f2c3a481d703b623fc151836111ba26e40ec812903ae15dc0f4823d002a00740ee87250bfa0d04059855291bb15e40ec812903ae15dc0f483150b1a25ac11e856f0ace237247fcaa113791d260f481d90252075c2bb823d0ade159c0ed85791b320a84152836107261d24345896b11bb181c7218725069626046868f9c879704a400a8023079624dc06c88df019e2d02363c39f0742248419788fe8aa70d2c83241e983d204a2162c12903b2075c7898f53047e3e4a132c4bb007a3ff2094c1d903ae248c12f819b033209944c98553124604a40ec81d704be066c49d82651d1a25f2132c99321660994491812903ae0b141cb88dd0f221a2c15289530d8d264e4ff892291bb42cc4918129058a0e5c1c9896f06c209940ec81dd03ae254c130825f18aa4f0c3018725010a066407289971302237454d893313350b164918129160e188c000908d124604a4583839b0c4642cc13289230ade159c0ec81d704c2097c4a9868b0332514c3928345132e264c46e8315058942ce4918129038a269a746c1d71f424e4474642c5930241dc4cd426583ae076c491812904ca0e5c15081c70d8d09960e480271246099416289b884cb248c2b7856703b2075ca298923025207640eb8265293a24ea853c7072605426607e8d249b33076c0eb91bf0795093e96c824f1f0e09046ea424f849e090c6cc5089872a1bba4c7c98f004d42161b68768a10314bc79c4f2f869e25f2721c1d903ba513a6bbc23f1f1530d67fc8f6b04863cba514cd7705123772457c8af283e3c341248f4692cb43240e54933a2f230d408f491b8766423220ec5790ace15d42b7841d03b223dc4b289331236266c073834d041a5024721853b0ef628a283fc5310932153283cc53b1d0527c6244862e9297149c07e89f11c7a252a83bc5271e7141960ec81d71549417e79e805180a2133a829c4c107de4472821d0af227140d693492b70ec51a7634d86170d390ce603a80470b464252199c33906660dd2803c13700c61e4a2f0c063016e1782802c7470c213ffe16f92b4884f109c865859903ae47242e184450c12182ca288db09ffb04dc78547038e060b841a14ffb80764eba01cc72d00721cca7c7c035085e45c27c6c137064605e23d8c70f0f613d6e36f93c71f0938a63ba93b30e12194432b86cb0e59186e3b6861b1c5126be4d78e049a3b0ebc68e4f4587464e2a5a8c42516a13cae0c592f88bb716ac2ed4ebd8bf64d4275dc5311dd90d5e3b783569d37077474d4a238a6a288a092c3b702493ace298924691670e5445941ad85f606b2592c36b164939ce3bb88ec884f166421342f187020bc2142c289050939c60e89294864b0e8c192431b90920c6a2e7c5cf2655103626a840c9a3b532c68e430ba1360c2a6d8c6531b6134861d98d2090af164c42b4cb9876632e2468c77511a139267ac8766938b0e441d689c49c8b0b8435a4b3f890a122459f4e01894e3cda4e2c7731eb627122eec76d0bb937f61d68779059d37b63b88eba9bc70edc1ba490f86fa243a6d5c37d074214ec37683c3022a417a611c37d02a638ba361c39718450c5618a86c3075a4db2361c315072e0cbc3614d738a3611bc27843158222005401180d90629348e07e831c8d871b0c876434b869625ac1a68968862b04a44918315168307640eb8df11bfa08fc70049f9881239224c6d4931c891b0e4c6925f02221dc4363812903d21b0c70749f193320d244be498d822227c41cb898c93e304443b886c7131e15bc2b381d903ae04a470786070aee1b0a4c7c55104c9157635d86b90ab924ee0ee81d707260c32495c34d078124761dc89158e0e061487e8901a6b64c0a472c37d07420f941e1480186fa0e74a6c8d2312291bae35b88008d8b4acc2a640278d8a23f401381dd038627e43758c5312011bae29785670af21bac1be83c32a1a211450587e111c923f64fc81d9004e1b1449d836111fa070c48088fb83ae2356297837d0786348ca8646c5804e09943bb81dd03ae1c1c167876306c252bc7a646418eee0b3a013c02713e115961be936e88cb0e4c49540278eee27e40e18d7308ca1da4132801d11da240429781d9002a075c011892b06ce0e4c0e380d9218e043c09480270a9a2d0432081771e5a159447d905511a919062ba85670c82) (ReplayFast.packedGroup 6 0x155c0b384ef12d6356c22a859711021d6c8234557937214a401c81ab117625541dd800b039602b42ab9457034d155e4dc853b0a52266c45d8955001623d42a184810fbe416c0db80e529a5002645d8955133613544dc853b0a520f541e985570fbe1f8482d883d108a06d41e080091a99155e4dc8529034e052401c81ab117625541dd81cb001602b49b185568017002c3b689ce8aaf22ec4aa89b92096416c42192ca801726e4280876d141900262ad800b0012155c19187dd0df525563b68773137523d644287e11106416c47a48bb91760f447dd48f5835626e401c83bb209641340e5816712a922ee4dc853b0a5222ec48f88850a860f4c1ea85130f5a23d498789a291eb071447a4a078b420fc245dc3d11ad6266c4dc88bb141a140420489ce91770f446b583cf1ac613542ad80090aae0b3c38390fb076e35c486286fb1a6e486445d8d29101202546ab48f5933606ac4dc8039039637f447a84092969266e50389b91336275a503c9f3137214ec29483d507a6281c28987e914171b5c4dc85290eda1774148836106ee069c0a48a039406133a503c3cf0eda17741488d6306c2280e2ce84bd9c9e12f24ffc66311b927f6a548a0693db0eb487c84bd1ff61d9a318ce411a560e5436c85150c6e18c428c821f06d21ad43b1865703b121461ea83d310a127961be93a893c71dbc93793d493ab12b49a542c58ed242141b082c50a4218643ab49cb8ca20d5a4e2c45d0c6a41224dec185270926e601c89e48fbb1f740bc490192020d7a4d3c3db0a850a4e149847a93431054279499b89f627724ccc6570601264e3b3876b0cba1e424c7c1250f21263632b88c093170ee487e48df8a6a237a4c4d1810695260e3b890c68073072401c89a290a3520c2978850930351ec30246eb918a1f84a4186eb20d900e60e180391211252e1fa8eb290031dec32e915b092635042a6950f0b9a4b0a39fc3f307e2003c89146f786da0d9c4004039930227ec01c873f079e0f4446487710dee12544a5900911ce11ac50b40398e7e270c4f987830dae00e24c0c9090a5e26041d0837f0e6a0f541e987d12a1a210c42286b7107a1f8429e81a713ba05249d584bb13ad26064a5877713e51cfe39f81c3121125f620495268e7f3afc39f496b87aa0f4c28987f50369253e1bf92fa9297431c4ab473f93f6253c286894b074225ac39f496f8e0e457239fc73f1d76275a4b5c50d12960e844b589d70e7f0dfca8683c309761cfa4b5c54b0a9214f44ee84a7081245744b5925708ba065444084cd0b424bba4b5d46d0eb645724b4c71b09ed25761ea83d30a261fd43f481b7022a06a24aac14912a702b40ce494f92960e841bf873507aa0f4c297921d0a25252e0e489a292871ddc2a6493b8766200249bc38d225924d60f985f504d124c616c896103ba4802197c6d3004506f619781bc92473fe46ec82451f152486a8b8cd8923f0f4c1ea8838923701f4828491997422dd46f58baa922f310467386bd19f523fe11f8f54812b08fc04a46f78a66426c47e86f707e123f6299909b0eae1d441b083950b4245143b348fb89be136c76f48f785b2392a479c7770ec523c624490ac91c33b7c26d8ee8825b04b42b041eb85f607aa37ec6a10df907aea0d81ea8c3717043928604802b005430d48df802a271246ec0151c91236e00a8e2891af005472948d3802a38ea468c0151d59220600a8f5890fb005448c484d802a34ea417c0151e61200600a8dec81e7005407947f9802a20ba3cfc0151b61050600a81408e9b00546b44749802a2132386c0151acd1b6e00a8d608d9700546ae46c7802a1b2a329c0151a91184e00a89428b9f005469045b9802a347a2c1c0150b9d15ee00a8d028af3005436d4575802a34022b7c01519c5159e00a89e28aa7005432944bd802a2c7a232c01518f5107600a8ce08797005465c410b802a042a1a5c01518f90cbe00a8c20862b0054468430d802a2a52162c01527bd087e00a88e083d3005450d41dd802a1c320edc015141d076600a8a0283af00544fe41cd802a27b2094c0151395036600a8880805700544c54027802a21f2011c0150af50076015801583d204a40ec81dd03ae15dc1e5802706c2007406c8395002a34c41a08725145a245c1d088fa802b075c09481d90aee15d4013801d01b20e540f483930b06005401180ad1b6a0f2c1a689990bfa24c2011c1e903b204a40eb8577047a15bc2b386090eea182a00ec015004e0d840f481d90252075c2bb823d0ade159c0ed81dd20ca26247a780ad0d221a143058f9505921c941a0801d085210847c887a31f2500760948955041a260a00ac1e903b204a40eb8577047a005400e8579039a0c54011858d01b241947878f4f1f3a3cb459e80b3058a3e4420c806d0b7a12dc3fc884f221a087c2dc8ecd1f3e065c39284cf14150366013836107960eec0ec812903ae15dc0f481dd069e0d2c6a1897c8047073418a802707960eec09481d9002a07740eb8023072623f406c8b410396033c698894f126a0d3440041cd87960eec0ec81dd039a23dc18688fd11f6072c1ce891e861b073447b81e90796076409481d70aee08f400a801d0af2236c2c6834f20ca3c3c7ce8f2d167a02cc2c788f30d7a0b147c884190e4a1e7c7cf41cd804e07a41e58129002a075c011874d072a0e5c46d80d911ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ee31e86ee93e718ec84549eb85be13924eecc8b190244a460b49d784ea0a824e7d269256e27624e1c6bd15ad268e0bf801c9337235c229497f85420a942c9923892fb0d2451e496590ca25d408e47dd8382047215dc11d0ee6219208ec865023a260c6688865023a2a2c6418bef03862bd42a88c2b0ee20df42998e730fba316406f899b1746344415d411d823a33321abc65d27aa456c68b835706c21bfc10f81d928bd22469a7821e823b320c08e886527a62a2c432828b15ea22445f7491fa67a007208ec11d1999128e40b8379073e09b42519086823b2a2c48f811d192e14a44b290c9176e41541ce810d1032319a4b2c3d7160904765458c8312ca0f5c57a852906fa12244cd8f570fca1f843e48845023a0f0c072839d06be060c62c496592ca247e641891f151614a45d1905717dd247e6688865109a0ee40e547d98fb20032484c76d0fb923ae37f857a91cf18f431a80228b5322341bc85a88ecb41f432f83b70bfe1dd491087650dfe07a245dd19d0d62533a455c3830351224629d837d1d052196669867f8cfe072433f8865123e3342432c67f10ca3344249865d26362002428c77b10a1219633f8c8319a20dfc73988910786211446287e11086416c54581c30a7e22ec62c8af517de276c68c948323da039c0d880c9019a04dc311816d249e1e4c615886f1bd6141233fc67f0776219233fc67f03951c0e3ba93c68cff320c33f8a8b1156434c381839d26e23162455ca8b115622ee4cd8ccf12fa3452455d0c90cfd0c960c188270e124b0215dc26d01ce0e7c1a48325057519fe33f8ccc91230e7c484467f8cfe072ca0e8cd08cff2194545867f0e060e7c600919916cd1c0e1bf83c311d6211233fc1cb19a2219445583b910ca2a2c1bf88bb17de1f441cf8843108a211c32a90771c5e276c6678c2b10521f846a387a90d6e161c312814f05e6052c35c8d19019219fc1958c590306209ca1887090e06268c397432b92ae0caa33fc8910c9a16b433f48ab9156239c1ce899d17ad239e1bf90770786188c927884491571f441cf884520ee188c927486592fe320ca548ccd107e21944738a8a90cb2a2c0e0838f0a4e22ec4558af5110a544a409c81310c926fe3d0886491d71f8447549bb876e32d2498c7e125a50ec61c9819f05b2060c1d8881924b61d3449849b9a3224b824d4c2511b39268e39285f911a24c0a4cec183166525fe4bf94a91905266e0678ba28f5f14ec3d78f4892ff333c5458c83038225fc66649878b3251f24bfcbef0d3e2bd24bec62b174525c63d2855c92d707ec01140098012401a2f0c0090bc11576004855c92bb002469f47a580121e924abc0091ce12556004945c8f3700243cd400d801200323c9c0090f2521960048864911f002444747a180121e823cbc0090f2d22460048890927b1dec9ea491f8eee431a178c8c50e6a0bc4887491586fe0e7c1de88450e6a18ac13682f12211049613a83b5033e352c092865f27b60dd484886b1233a1c7a484c39d17ad23d6442888d1a8e53ba475d1a11745239e5dc919919e9234e98a8d5291771224667461d8eea187243ec37f20f10f5e6d583d6857f088c15f80e5144121b643a90731abd2146249861c909b1db49a784bc8ffb0e7c87047f58a5243823eecd1710991bee4228e128c3b456c32e86ff1a2e07a43cf85f10d25155e03180e909cf1f84004838b0a5e520c0d48137006e46f21eac201247a417a1e9c39113550f464fa81ca86ef1dbc61b4009801227ca175c4a712f90026004891d05d50d5618c9419132d0bae4dc89dd09f6275c1e989fb07a200241aa876d0bba0bac87f8377130e268c8ee897087a7139c39a8009137214a41ea83d313ba14e441e885109fe220c46181491386150c83686b7099e0fa418a89eb091206fc47344e7937a00221e8c84310da00244dc852907aa0f441e985570c3a1bec3b680e31a721bd43ee853909ce20f40b38d6b08ea0d7a3eec0090eda31a44ee46fb80120ee44dc8a1109f6245450e461d8aae211446287e1108600241dc89b90a520f541e9873520da520c41e8539122a12ec5004557908a1f844218009137214a41ea83d3137a282c4fd8735107a14e44ee451387661c6c4c943558382002648489b90a7614a41ea83d306aa002439a838b0a2620ec48f87e9119a22148368543118e155c4d489fd137212240e288ea8ab7165c468435586aa1cd4004c00913f50d5600483d307aa26e4294853b107623342ad83550d6e41b44fd455b937214ec29483d307aa144c3f48009029221449aa816112fd0d564dc85290a760f4c1ea85130fea0024267855b06aa0df41c1838b12d626fc4bf8167182226749028a1d094e06749fc87fd09e5156e1e983d5137214a429d883b119a00242ad862323da27ea2adc9b90a5214ec1e983d50a261fa40d480c7001227ec2ab89a30c3a0e9c4ab90a5127a46842ad461d937214a429d891f110a150c4ae855b838a239a2abc3d307aa26e4294853b0a261eb4965400b8f460672004c99b0012129c29a800b079e4bcc01c87550d9e155c3b183010589155e43e88d309e10f3e25385350ea21d5c370803986c20d9c46e861d0ed1002e3b689f2801322ec005800906fa2552005c8bb07422552004c8bb133626e429d81ab0a5200e41e783d112aa0eec0e5800b015a23d42a184810012) (ReplayFast.packedGroup 6 0x1d6c8da424b8532002c1e48a1d071e092c23d845f128a196428f45b38e2a391228fceb7082a104c86285b308f6117c28f88570c0a159c1308c21052e0b8c00e45b3882a104c2d982a5054e13bc0f8836f12be2692125c41508260f6c14c800b079228741c789f90f1a031c021921b2276036c13b8e2b12660a8c311900511ce092c68a8cee926707cc468478d80160e3c3c686170ee618fc499836f18a51e3615282a703e61e3413c91d9004527e61e4838f0eb6229c2d9804325da066406d913f09ea09dc0f786b28b6722b42d948a790ae185c3b9863e8b670a9415381ef03e207cc4d2875d25990a6614c89f929a64f9411d921904bd0a666bc8a1d053211f423d84131bde0bac2d990c485d7099c175825e8533287462a829908f2508c11d91b4853328740058c551af20f241c790c5031631640ce82990eb6012c5eb88a698b30e3c0c5819d0096468c89f802103de059262ac26704be16646274c4188be251261bc4af134a1aca613c53701b644ec8eb44e9a14a13a41514b2d81620852125c24b096e12e40cd8ea48497403c0cd84bb1d310906120824b165a08fc6ca84b71b352cb66c784b71b15092e12582451e1212dc7804241965a30dc1208c26986f3da425b8f5e986b30d461b8c41047e35f425c8d949883362c25c8d7a986f092c1228e671e0130d661a8c37048236bc25c8d7e986f30dc73b4c35986a39aa385c70b0076182261ec51d0eb930de25c8f5e986b12e479149a980924ac2491cc35186e091c1268f0c8493248c4d48db904923daa61bcd771e8d309603d807104cd30860f88260982307040054b3d809e0fb459e4b1d84ce09a420484532432129c92b823b22b9275e3d78b1c8ae30eac13a838f214a22b44eb89330c7e0dd42b88617239e0244172813f04ae05fc0ce4bd78342433259ed23b054929663598520948b15c417283c924b528766fe800a943743148a184f692f7451c03c841509ed24ce153859f0541185635586148d671acc1ba475d895a1acc92d80228e9b12245f94333831e26941994657a18a1c942e2932309ed0c062fa937283f3272c44080230cae1d8a08fc439085a36f2060c6690601002e005853f03962cf4060811f0eba54120dec185037903060fc80fd018102be29a80ae83f32cf429f80c10396262c1dc87910e9a07e2480c39d073e2962239c03b0e65047e08f800b8a7e072c06090990396061425384f30016309423987908aeb0e4c90a411f823e14fc49981ca861717342e0845482830fc42d0830a823f2cf429f80c1023e072c0c2849f0eba102479b8791077213dc28a84ad12f61c5c0a041f9830a265423281f9272a028c37185750e8e4d044409302823f14fc0e5811f0eba072c0c289010eb627ee20493e892030614480411f967a047c542497d8726197407e8cb506021d8c1b487110f3e07ec88b400b82c2126c0c293b50016495a08fc53f0396047c499d0990181047e9c9811e908f170c27b411f818252e448e837d023e0f0c1ce839f17b5047e42287e1209a052442387c9131603940dd811f09020f6c2048bd70eb9047e9fb811e8ebb06143ae4633872e1454256875513f61d5a175c5990c0907f63b68c68818314fc0e581fd05d614fc06081ca878b3f1c72881171b5903060608c1119110306060865d26061c5c388879f0dea262c081810901ca07f41458529284a434c3198c11143a286c499897d03b653544978049099e1adc1e28843108a2314a078a4514f23d145304a1d88d62872499cc31143614a466f80e503b65354042892f0092133c35b950d12660e7ca7b4a1b8bea1a5a0fec53f03fa072a274c04d227907f6060828b0a7e072c0fe8d25018107f629f81cb018214fc32e8537033e262c98184e903fa123ca9441fd8a7e14dc608819f1316030432e930309d21c5c388879f0c6619240c2819f14364fa40fe869118411a5631d934f187a1b243cf85530bca1a52610c2a52436169a608d2c7018303046088c210a7e072c0c29257184b038c23a898a984314fc3c88473039527161cb8535094e1c4438b875b11ce27146104473872e14d4253819f1316148422e847326061c4438b88e7184300ac3ac4c11818226f415e4bd789ee1d6c9f44b67952e29ce5358deb1555266e07183b912f503060608a730a7e2d9c0e5875d9e6e12b428e851b0a2a038c4c583b912f6286c053855a818329cc20480c109cb062c4b440c194e6102429f8bd70f220e5c5b38f3709ee145428d851d095a12bc38b875d28221d6c23f925b11ce139444087590182165406c899a97af29cc5b3870722c12d9e29f934c94e714fc539818b0e3624040e54a738a7e2cf424f83db14e654146128f9496830d240f14b3d8a7e24740e54b1f88a2165c77a4a3b84ea378a2adc40928da4f942ad845492fb2c7c4be8a3a963f0d3c1a68a628283239ca2c8140960f496c4404add8a762b72580ce1b1ba2044c72b499ba7d213cc24f84af1335270e4e18b009543122466d4a9b83de416254acc1b194a1af464846398912321a319c3b90c6618e444088dd0d064c0a516c6510c41289631080229443157c2e08ef508a528760dd9256935326a44914a1b869612bc8474a178bd617dc0114a1188261c2c27b41bd876a06f2507c4ad09e92836a6084f29417062c8be4a0183de026c96a49fd895a45724d1c1891345)) (q (ReplayFast.packedGroup 6 0xe3c29f849f0c360bac3c2897b25e201f427b84f1079201e461b407d80360e3c03e94790792041203ac29504c201d40cc8a1a84c30a54058853f093e0a6400583c90a7e127c14a8413033202941c78dfd1b6e098412e860510ae44fa130c26124a207cc61e888109e9062627884f3110206242b980dd160d0a56005878d001614fc24f83c9052a431486c847d261a0a7a14ac3c9093e0e3c12f826703e607c40f78ec50c360a543c287270bda0a6461e841509ea065426791531346269461392aa852b315414a4105820a0a5a124d0fb139e0924a33949a8ae306244d04295893e0a5423e440f881e181a2acc9a31e6d14de2fa80228a2344048a382a08043002c010947e89f309e499c44e9875a27fa19fc715067d13961d48e2a867f062c27c40db8eae1d4c29a92e4804300843c780da853f1d6c27c40db8016008406d829e820b48cc17240dba6ce0e3c51d87730efa005ca2d91d1020a504400980db0ae10a7e0058f67004104be13a838f09d102fe8e084e52841008609780bf091e1a340108a1d0a6e508414f84a71c0245740ca81990e2e364c2238510853f008409780bf0a6e002c0e08773091e1a341e48481143a0e3c19f852919921a3c14f80e50d662b2c60783a50ab11ace3d78afa853f508414f8195033230d44c38d928d5b0e9456e468f97b61ebc570468d8042002c0e0812f090214a44eb8aae8d13129c50f46018b264f5a207c40f0b8213da2d9c36f028e269228fc45508a2165c88c412f801602fc28f8409025e01c40e0819928de455228fc00b079202fc0108a1d0efa12c6204845527ca51ec8d5433fa4322cf484b913e825f102414c40bf801602fc3be8f3a817f002c010812f09620084097851f143a002c3be860d017e364c59f40bf804204bc28f8a1d00161df430681c10f8e14a419f80bf1f79147e28390b6825f008428f8199025e16cc3478689141a2264a9882a48b673cec097c0210a3e002c0cc81c1143a508c8e095310efa18342bb8b3f0a5204ba28fc00b0efa3cec28f453783160c0228fc3db004228743068fbd1f2a147c1288da48a3f008450e8529182204ba258c1c128c90cfe58d87af155904be59187af156502fe42987af16450086005838f0792008405f80710382066400d9127228e22b4841812f0d660cfa05fc02100160f2450e838f0a7e12c425381c10a3e24d469185b30a6e062c05f45b38c02154e24790928a6f006c18484a729460fd4456833f032a510c35684ce8a3f3cac0e08309094e0f241c7851f1e6e457403c89a3288651e48a385530346420c06e82968a3f3cec17544b18042002c29f851f0382528c456875d0382528c18483c9071e12c403c944328f2420c3d3874b0a6d12c62048f3709ee33fc51082670962097a28fc02100160f2450e838f0a7e0704a5188ad0f3e24d428f818b0b663094133910128f208ac346451f801614fc1c78a1d079200840e094a3115a1e7c3c48d230a6e0c2428f87a79346510c0618a588f3f127c175875d831604ba175c2950eba01ec03c8c2518aa23e4175475d852a1fec8aa85cb18a91a3671581e88b671a2c2f488ef054d169e0f780a32105147e49a801b1a460cfc3ae86b30bd23094880433f89ea2684a08928e825f196438d935a80430084795812e8043002c3be800b0a7e2874097833f004101160248045099501ce039807724ad0cfe058819922ea127c3ad833f188241d219fc3c9071e0a6403b8413081227e428f424b833a26840ed4021825e3cac01040bf89e613d420987150f3d0086097853f004202fc3008b1c817f129c58e915d0bf61d6c83a845d1101008612585a70496002c19f8d790042036c34280bf08f50cfe00781f104d21e9c12f424b8016287429f849f049635e2180c6590e361a32097c12f00160f2450e838f0a7e0c040c585b30162029479d868f227e095c19f45b38b66062c204896891df0dbc13c83430e2a008a341c6590e3627f446845b39e761e2434889351a461924133822b0f3e12b42d94301825e002c1e4838f0a7e1a0c058809b03323cec50d87890d221a24180925104c214dc4778a0d0826118c3ae85208d07002c341878d87920e3c14f818902fe154c0f781f1003e26941ba86b301ba4572341c12f1e76169e348868904ce431423f94c1236a08ec279455384d2097c2f790d4896317ec0f7875c853f102427b8f370eb6530214ad0c50f190a4e1a2834304b24922010d49f04ce00842b590d48497527c3fd856b004217042df89d880430f241c78c1304d245b489d80db052a0084a38412f8016092c3c483c9143a14fc149812f053e010c05889452276486c13b80bf126e192423d84b10d061a140f985a6853f3164345829f04d104be149800b293e092c3c4853f025e010c0cc8945143602fc18084b188f6309c2568552825f002c149824b079212c4a4f8a1b033a04bc93f91e68963002c3c4838f0a7e05fca4f8d23096244ec4d286b3184d12c6609812f218a523219fc3450e3a0cfa149c00b04960f241c78d790332066c258942308260cfc12b82a50d0607a438a8292867f0c0419f82e10f3d12c66bc80a5013622b450d83012846104c499879f0d061a2c149925104c212c4a088296831f063c7ff4933854a0a9c0f781f306de26943ae81468ff74354175478d8ff60baa125c2990812092a14cc47d08f2) (q (ReplayFast.packedGroup 6 0x4cd40d2850f094516e625581b487971d543ab859b0795169e136896722c653a2269d13304ee1fea0fcc9cb0ede07e2162c76f092e456c75b91fd08fa173416241f9831a07e446e88810d9e441a147c0ab281907663b7899903b104fe269882b1132321466c828f18b616e461683930b4e0edc9cf878d027e0d345a445a799b222642dc8c2d0a5e0a3c62d8c8507422fc43e8950d1e72210c42286b70c46416c3f08279240a520c68c8ccd0292031c2d38b49284208341a688a70fc2520c0a48393276a1c1ca288eaf0e5e008c1b4947a914f1e447b545b999b222641478c5b0b724a1c5f845b9990a0a0c39a837f05aa0e841a49113108620dc137884513c2044414c816d09cd0a3e64283a106fe0f0c29788452a1a1f8435b81a702920a3c47b8c2c851f0dfc0d38149275a335c66287091c4e1cbc14785b8913332141d08cd519b21f0c5d244d389a620ae0df8af689a7226441584d319ad22666428ba522ca210c82d882b1132316c9028ccd0d6a335a44cc92d19ad0d5e09f815706ad103e207860c83e717e40f982688fe71db43f948918eda134a2e7c5350eb2173c13cc27927cd215e87a847a90a72ac41a68ade909b0ecc9c147ff8132007209fc275027d07fe1d987ff240207fc3b5482f8d9617741778361238e1da23fdc15702ba007231ac76d0d690d663b68d2b0db218d41ac872c8fe70edc95d87670cca0d6209fca01027d0636253818c8fd70e2c39a82d502961ae417c86bb101e0ca413889568f8f1fac90247c38a5e49da3a9c397079e18d4386474f84ee4a6235ac2cf0e0e23040fd83610e52471c3a944d3a69e0e5c68b884d12120da435a902109a61d4a35ac5150c6a239c3a783590d6907560e981d5106d1e9e29e896c8f3f1c242dc478f8a6213323c6d2ad129d1e161cf892a8de70e2c760430d861a1bca3b2c2f3106d0f7624b861c852f1fcc14b4189873e0d2416a83dd03111d7624693e48e97152c7f8471588c64692385d00b085e372a370c275075e27aa36acb551b751b2609b895c8d671ddc3838f4d0d051a3e383868302ce3d32346c777259d1a0e38388f28b1f29c42448c5c83d7163c0f5465b8e9a296a2e7c6cf0dc2173a329ca91199235645d4464f97564b7c549463d84f6007231bc7750cbe1d949d993be857f0eb415f94e0853f0e4c3b686d91a564d3c31a829e8c6718f43a386350ca6389c2e746318ef237da28cc27b0a3117961b78365062113be3cb87c289db1cc41a183410bfe17949bf445d873a0e8456d43ed890631da0c8ca8f25be2e9a0c6c53525e60f3a054cd550f1e4744336810d278a41d40c6819109de13b424f845d08be007444080a920864b42054c3ed015217ec229437b86f60de4524461b8cb6530a2e5d337004514661d7912c8a2303e400e44e982ce139624894d283ff172c9bf41638dce058c0ff44d38d92008a258caf909062bb2230c4a70c65109e5508a9087cb0e944f243c9a326467a1d4c70b0c1907e63b781f886b31db4448435787264a2219cc7751eb5095e12b8338867f1e0c6974333872e27ca18dc76f06ad0c26005896485d71db431842e58eea2632157c7231ed90a8612e8426853f1db428c429986920aba142c73505090a5e1bd831a852b0e849d3429387160f92133c24d0c9d098601e8f0a84930e1c1ac41fb8eda07ea120cbe709062fca115ccaf0906336a114c39f07422b0a0ecc76f13960e5411481d70a2a1d4c31b81d911024d2a114c39503ae1d520fdc6d5105d07c6248937c80a33b14028418986f6444a09fc1cd210504be204849105310416a2886dd0045030e230892481130e0c60e401b972e06a2005c01b0f1e002a00bc1951c01002e005801b002e09d41c78c070cda4744a2d812f01221c44311800114760b9409f80dd22225014150407980024d949784075918a01d2010c5c309e1006e00594a9001637f4044801b017e0eb41c78079004228fc2bb8d93008e06640398e010165022600d80c30112002c06183ad0ed213a487d8dfd003600841c78a851486092404e81990336029c88e8f37186e07eca6b89228187006c05f8a1d00160f2400d80210186290c0c48d930962111c08241898812002c01085290382066479b84f70a361d6c38d946d298212040728a770d5a28e2082cd9328f6181c2ca859904822a5a061ca1d00422a12044d0fb206901f60248ef480f31834a3d86070b3218042c983e90b2a0a8c2678277234501d692e89308037002c1c7943900ea02c403a80790036002c3b9871b04ae002c1c783a90042062c1a1836f05460a8431180c71a2a2a4a03cc01b0042062c2698f2b150901d600d807508122c742fd865911a212b419f4075803601d4115800b00f20e3c1d48dfd0e3618142c9818b052501e600d8075045208ac005838f075209a40f981f1003e0ccc47784e5233a16e203ac01b04be099c0f9807504be07cc34140758c36472a00dcc1100160e3c03a801b00f201ec0449479228e144486a801f210615ac17283c9052d01e603c80b1001601d4608912700e2451c841838f28f2215c29f849f00fa043c061800b071e144400f94790036104c0c48a450c7d01e660880750612002c12f826703e607bc03c84090bde04120c4d479003e239c3a59308820b0e3c1d68c3d031101f61c79479114e455203cc1ef03e6304403a83090016) (ReplayFast.packedGroup 6 0x24ae498951b125524c605789ad125722b453d49259186233482d87e7036a51dca4148ad89121eba248c96f0922146c456490d8eda344a479c8f319a124261498cc291f332dc4e388f785d20bb22acc4a708121244056845107d6156422f80f708f123ce46a8893191222641d3853b06fa1bb41e1884320b606dc82580e502ce139411548ef960649dc55d48d580f62bea44ccbcb02db05b45fa83598ef20eb4486416d80f62fd41ac8ac317be0e841bf853b0a4e2354472816d12a22fac8258899036d05b61ac807b15862f7c0b683a117d648145f7416d97ea0d6403d8ac317be23941d0853b17d6412c0db816702d205b49c2895b0df6257246ac3a11666059c5f5904a91972fac90248b989f60472276c15d0339128e3ba82d90e120ecc276435997ea128c1ac8bf6915b02b42ad44a397ea128c5fb856f872a1772172c2e51a2623043288104894701ec5fa8ac3112622b45ff852902222f941d089630a7615bc421884520b61f84850904b036e128c7ab48ad8db21db46898bef09f62fb2453c6c9036d229682d89b112a5226636486fb8fc21bea364c0630d92069a449c07b05791fd686e91648fa71c741a285d109ed1e0601b85e08adf2f948b28b6e853f1e4c8d8407b853e01ec0e08bde89874b845b6449b842e0ada14fc1c1053d11ce05290a28573033c5ba429f853e01ec60b429f837e070415c807b21320a7c64493c902c20e4c1dc92a70dbe126c9da939505ba43d41a588d11f0a15bc21d847e853f32243c0811d0a720a7c26184fb14fa323c6498489217649aa15cc1c100f6426423987810572047429c8a7f172a328c12489f10c46537c652447380f642643c0911b05731e041dc899d28321f4c15c86d90eda34e423984bc8fa74fec24d8ec5165a3cf215cc11d057214e427d8b8f191e27c464947858ede43fa3c0c00b0382426448e898b01ca1d3653f8b950c9e328a329c6dd11a1193e24488b8894b07dc88b44658e1207fa1d8cc9909fe31fa1aac20d16690ae627d8a7c83fb13ec640407b837e01ea077c4fb1871033615a82b903a203ba03dc0cd00f62fd2066c07b1862033403d8a90819b07f4066807b07620e7c1848539084e0d521d8c30918ea0e0627d8cc883fb033403d837d08da21143f086530a520df41cf83bb015e43fc08e8539045a03f40fe42d3976214045ce41fda0ae2f0a09cc13912ad033603d8a9100f607f41848cdf073e149c29c837f045a0a0c1c980cc83fb0e7c1be807b03fa149c16988650a7208b482b909917850b4e1cf837d0786210c40e83bb030a14fc4c5909901ca1e44071899b0c963f1c8a88489178507f61cf837d078621143f092e1178d01ee03d889100f607f452d8a670db20e541cf90a102920c4c18882dd0eda038c69c8d2b0e0a185c2cf802283fb0b4c03d81fd17961b641c041fd873e0eec327853903fa04721c0c76d01c64fc469542d385a601ec53382eb151d0b4e03d82d3094a0eec0fe811d05d62dac97087e1110a14e4294874d0a850d561be87f485a701ec169852920ae2dd2124c26d04910b4e1cf83bb0a52428482b814905a6047427f8ba70db21e049e38b9885a72f4c16d83690db20c4c0c2819d008e119203dc2d306aa0ec41848a670a7212241c08bd106fe439c54e839b073a188c5e487090306209c2ab834306be0d141b1836f00f603ca1d8c2d306aa0ec45248a6d14ae22c4839896687630b4c1aa83b117a246645af43b189120eec1cf83b121ce247408e43b18776307423688450fc24b845bf435586aa0ec43c287d312020dfc1e1883ba17621123e9c37f0a4e0c2429c8489153a150c311924f11091e161aa830915260ec429c838117ba19f61ce864e870314e41c0464f8a520df411643558c9e1e14293899d06aa291c480927686ab2674327878509120d54432853921ce27c41ce8b6086ab52e40c28707214e0d54325867d16c11e165308b6f09121e14856464f86fa0e7c327852724ee24744328539045a2932327c39f06fa193a3c2c91d0a7221921c0c48906fa14a43fe42d385a60e04252d41d179d0e064498bf285a70b4ca0e8c2e85a70e041cf82d311262aa41d88a75094a07bc46a44a586fe0e4c5208075108a1e12169c38107260c24141889319ba03363e888450fc2149c1cf853906fe13eca8690770b0e2124421873521423abc7ab82d3019a032441b82710c5a228445288250fa620ec252815487030e0444c941d14d122661c0839f11262aa4043907691270c543ba93b68c9f0f0c42287e10a52193a1c0d41d06fa11b442287e125c22f142938190853f0ee414f42099d120bd417c8f1904123f4a142c381074e0a12415c2831fae4a94a39478d8cbe1a6a08dc52f0e6a4d243e5811b23d1155e1d9870902fb05f444942f18a7a0bb61d087d11086211482d81b70aae06d2174c3a10f850a16136862b0e6a0a12146c62b04da0bc2142c28d05d20a14912428d8e6a4aa417688cb05191d56009800f03251c2e3ba8db7043e456a08fc755023e1c2a3aac429086610d46df473b9b96108c6e244ef8b8e008a077c06509de03ba0c3c18702fa0732367c0ab0b491a563c08694858b1974162413f827e0c6c66b40e1a62203840ed93ce8bdb03d497542df86c61cea0acc2df02b249920c4c18917e104fe0e2813e8a1f17b401144a3826e05442f041a58fc2)))) (q (q (ReplayFast.packedGroup 6 0x42b43ef848920b633d49028c70847313b45dc4121818a04844ca815704721464a82423987ae03120adc3d7172904861eb911a818b01cc1ca8157010a028c1828abf0a52265411c80cf25c22ba43f289ab0f92048424284890a322bba039ca910c3605840ab853f00e6031429d8163071a056c9b486b722ee146449090ac80e7186c0b081570c4e058c1c683ab076a056c9b494db0d6e0dbc294832f0c7a2194253851901be01cc99e801d008a145c16880e5173212143568b868c7b2f1c5c387c720d9189e0518abe8c37055c30d8cef09f6140443285831985186e0ab80c502c6186c29d89f10c7a265428c86268c7b219427d94a919d5186e276886505a6160e4ca8519927e235a276c4fb17610ed61c683b502ad03161648157010a028c5748b11157e0e341d5917729561adc0728199033603142f2943c837b0b640de94da876b0b64a6e42c98776058a11cc3bb047252e4a8142c18d6e4da211ccae9157e38f451c4231876e14fc65a8d50845f42bc11c85c508a906f616c9297030a1fea0abc0a30a7e055ca7181ca82af06f429f80a3116a0edc113822f02ae05740ca90c70cda47443a492430c7a0b2c1b78231215e28349898dfb128d08be11381bd0a7e028c45a83b7033a19b48e890d711d20b241b7837312c2531c1608754844f26ec34c41d78efa53820dec53f01460b6494b88b5030a1fec4b08eff23a2007c5154185834614620b1c53f0146072a062c3af05b245f494b914b045e49f477f89610d52007c5a140a3837e028c08680c5064a0ed41af8181032a0c4c2f2944d27da040616682c70cca096410f872e818b1b343ff40a38146070429f810d2785028e051839509da0614080835f02f606040ca80c502c64c0c335866503ae229c18982dd1211058e1af8195072a4c4ca688163037a4f7411381d6837b06040bd83b5033e184c2c1827b11a5058e1ca83b528f63a6c45340c586be0e541da88f90dc61b442bd8840814714fc0e081bd09da0614989810106be065405181630c361e44071857b0da64f742f290f50c26037c062461b8c364ef40128dfb0bc9058e080835f032a14fc0de84ed030a4c4c85c85e5004a353a051c10106be06540e081850a7e06f427694d126260ed4a5f836f06ca028c2f294c727021aa40b1857b0b9a2542080c101020e1feca6a44ed85b2060c94b835f29aa04043fd41bd931e34e20c2c18509da06f24a8d4c1291e41c20dec9950379253e053819c927f037c99e493782c21b949b449359dba137c7ee48c794f20bac8568b8890ff42bc43f43758cd61c5c4ec42c1871a0edc463918f06ea220416089d88dab1b545aa8b5116751ffe36e87fe92671db469547ff8ffe15ec07149319df21374811492b8cc2251a3ffc6dd0d9a1c843ff490983ee15ea47cd44d0c7a0dbca72463d8c7a5132252c36f094a2c921c3c3870a52069a2f7c5ef0bf6008a197c6e70da615ea0b1d4e502c60cba474d1d121ae4b42463c36f05ba15ec16448a7876a067c8c781d7062121068ff93028fff15ec9814227844e418a351c38d29c11a6629f8d4e85d731cc2448a7883d3180c134407585d601ec44c807503d22bd46678529115a0714545441d81f603dc47c41e983d20baea54807483d301d40e281e900ea22646fe852900162a44456853b25261fb43f092e1178507a603a889900f607a2124c09f0ffd07a60e294a9001628dc55c8af92332092457e86230ee610749e541d98cba1a6a03ac07b11321ea40ec81e919062bd44ed852905d6334c3238ba3072601d4a0b464786fa14ec1cf896726922114149905b0fc2229c82541f182ce254a0f4ccd103b31ea417288d519121ea40ec81e912fa07a4294837d11320e9c29d81f120b606dc82580e502ce058425391750e22197432384810d3107c64218967175107a629d837d11323a0c54881e903e1189e6648501195d07c629d837d11323a0c54883a70cba189c0db80e503e233241e1850112111a668fe85670dce13320f4c49701fa19748ad80c10d321c440f4462786fa1fb482d87e1118a210c4b38bc72a3a231c5d842b38176007209cc8c520da47b42c38735006e0e9c13680cb101e189c15986a302710b963ba82e48ca7194c68947a98f52333c3d4811d113201ec57a8c83074e0df437690a10786120c0a48843114a32a23d4c89900f61ea46438af912560c24294853b132a0e7c47488431092416c42081b72096150c07281670902508c20a81cd21421d3c0a48932925701ec44c87a9190e2be415e837d0a5214ec4ca839f11d2191c42188450902416c3f081b7209603940b39423082a42840d48149018e0674055809f003a4a641b78365298d23e604f801c91e7416c443c9b103391ea6479889900f61ea444388f9057924362ac8f8491f32434a2884911f0a0df429488ad0a760e7c32383c3090623e41498cb0910f243415e839f06fa42841e18149108a2314a8f94510e0e12447c2888707264ed4468876b06d23abc581850115e123be24186ec910f221c28088ee910f2adc43a8af08f5323cc44c807b15c62434a8d892b132a0e9c29d94510e0e12441f685431106221c82d87a9036a059c50884f7082a24c40e6874f0ff624ce00e809f033924c638386451262192c3318105127e1cba498c70728a21dac1b4836106d64d0408280230cc21cba486c6d91219) (ReplayFast.packedGroup 6 0x53943af8ca681430284173807311a9028629482e700e60284057816d074e2ea466f8735071232244b3884303aa191a050c1c505ce01cc03a816d01422ea2057c2e700e605b405786e529be188c07a8ba91912169c0ef93f88143028454840f5838a0b9c05788b30dca01cc0b683a702c201d429c9369030a06d482d88830a5202bc60a82e700e601d4062c539084e150a057c2e700e60e0403a40a385ce01cc03d8ab8814326e498e407380e6031499993fb03ee058436f90f50bca028c29f80af01423e143018e25253a191410f86ff0af61882050c0a30a7e44ac051853f018a0f4429f80a300e6031405793330142064407e40afa666058445980af05a62f4c11880f904c5031609080a180e60314050933301f208c407a93fb03ee058436f85e5014624340c982db254e0d8407f810081f3058436f85e501f2089493082c706d24a9a050c0a105d60df406282e700e612d4143815500e6031417580a1050e24da050c2eb00e6031405088b301ea088a050c2eb00e60284111893700e502860de82eb06fa14a41d080c5014214ec03984b505ce1e145e381d70e86188c1188b871772059c50484ff0902494c5ce415585ba14a41d0853b24aa210c422905b0fc2412c0db904d1eae018c09b80d1019605543e789f70f250a1e1d082bf046302ac97a41d79186233482d87e70461028603982e701420bac0eb88b3044612d41568150844714a41be83a10a760b9c0b084b526d21adc5e387410582088c46141d785d60b9c03984b5055a054417582e700e60314188837d07420284088853b096a0ab4294828703ae412c0db82c112921b22188c1bd00e6058429a86e529be0edc26784cd0b3a12a42bd876b29a2190a175c48501890b7616082cd8a4e0e8429d93490447088c77742c182c21fa446782c12a390a1e29d83a103ae06dc82585291712253458c834d02d247a43c090a0837b01cc06280af037908c60da8223a0b61cd40db81d50d91028603980c5038a058405580a101ea08c41438222857f059c255904a850f0e8492a88f31085088e1d081d7110d03d616c8223197e4a5ca15801d01ea09ec69e42318a762e540ce8167194a089c461905b036a0e9462542279162321a050c1610dca537c6f9831727f217941b482dd05b607dc2bd80a10bda14420ebcbeb178d031629f80a300e6031499981cb03234fec0fb81610dbe179418b838d07564a9c16e82db046106160b3828708190316051853f0396075c06241638a52269a062c191018a0b3403981610a7e0c441ba8791071a0afc43281631dfe061416c8cbf252e089a0b1c5290a76150c17592050fda1f8446292e102c62aaa175c2eb18e2466453b4375814614fc2524311832214ec29485431786122452942bf8c8a0c420c8c0a30a7e44ac441905b018a14ec051853f03220afc0e5419186ea0314051853f0396221446287e11106416c166853b00e614a4322831110ca481446388750321129635181ca857f0e3415f43759106416c062853b171a0e3415f82cd171a1a8c322888320b603140398311057648145c0431182c20e341ba84a509ca4fe418890f503ee0b742bd8a2489cb1b9c36985ca894b129436985e4859b01cc051853f059a0b4e9c781ca859b01cc3728161018a0c5c6f993f90bca0da416e82db03ee08c62bd810b059903f655a8aeb14662b9c4f88539046219fa039c07305a603f2164cb8f09f62e4207ecba900e60b4c0518afb01fa4f4c039415187ae14a41d0853b24aa4284421884520b61f8482581b7266a018c09b80d10196055407887c10f9d053650b872e81fb03f40a683d7074214a429d82ad24aa4284421884520b61f8482581b7266a04dc06889d30bc1053607e807305a60ab427d850105920f5c1d085290a7649548508843108a05440a6905b0fc2412c0db933502ce178407289cd09ca2862169c3b70eda1b6449993f10ed103f629d807305a642b424493ef01fa328a169c07327de01cc1698485838a3222169ca7b01fb1dcc351407380e603f40518ab885a302b416840fd85a601cc07e88e51741055e1c587e1118a50bc0d340fd80e603f41da81c5172a2e3c27d85011722055c5c543b5949e294c525832f89f637f454542d380e62ecc16984fb0a022eec0ab8b9e85a701cc07e81bd14a90416a2887071c8e19ac332857b020a535c39742d1881242f2039c07301462bcc57d84fb258a2bd2113c1f5003901ce4dd807283af0e340eb407381fa01cc29f883f044e354466984fb1995089e41f853f1aa207f41748cc709f6333a0fec1fd190501ce03981bd2a2901cea5c8073037b071411340738a762a1453b807301620e94555892502c721d4553415b9bfa072a07ec163022206f430d82d109da0b4c0ad88650d463af407e91d11102191499b42d1837a058c29d90ad13762a820dec163037a04441eb82d110ca13ec41f8b8e85a337f411841bd82c620fc29d90ad07ae0edc65a8489022206f4647416381462ae4088812101460b44090816313ea028c8cc8af882c704440b143058e1e282a168cb03037b13ec962886482af51443838e470cf215ea090c0a315f503160ab8073018a0584a6f86e516720c4a062c1570a7e0314542858314dd03160ab8073072a06f4062853b024226ac1688995060a42b424284890a323302182c51905a50b4611c853b25c2)) (q (ReplayFast.packedGroup 6 0x32c2f080f103a6073c54f89c10f8a53a405687b70ce6023c3368d088153028400980a915f2004c0398ad1019a2ae4068c057108a2b0c114828d15f903360098ab900e6004c56883790a52044402b8843108a2b0c114881d034a09b485080d1019605240a580cd0c9603e429c87fd15f6120436b88568153004c57c80a1002601cc568852906f22ae4009853f0152117457d892d274902a6009927721422bf40a480a901f32bd45118afa815314d429c84ff21c22bec57684810dae133487a84cf0a3a0fa436d40a181f2320407c80a900e602843f488cf058a2772054c0f91902004c07c8ae30a7614a403980a10fc21fa444288cf0a86321c03983ed03fa2774644812f0d69028605080a881f303e40818101024201cc5bb850109f6125c5b98b7905a22df2080c10902020514664877511da315a0a2c3a101460b1466540a386fa0b54051410980e630a427d807318564b1c618410381f214a40818109024304045d0410981f214a40848cc70a520404081410982060e848b288430dda428482d84830292054c82581f1194d040e0398b750a7601cc3fa8543185e459424188431852307c82d84fb209613a461541018742308a07cc01300e62b445798013275a37ac3f08845120e2bec57e892d15b5038e5659427158103760508b8f01534eb45b840a1870e32040a98c1680af259c561404580e62b4200dc16503421312009c1c101521974145941d037e028403980df073203740dd801b0902004c4fd94b51521004ea0e83b9281606ec084810303b60a2c009894f06964cfc0ac82e326261c7c8a6840b21ea4e22009d41d0772502c08681bb0212040c0ed865d0516067c009815926d60d2ca87847700ae146c0224013a62604048a680132865006e03980a1037e02a406e941d0772502c145810d00f6042408181db0cba4f54071801b0fba1c4407c88a30b1a1a5a07cc07301be133c2c58f15078e37a417d8e18803714a429c8543110a0f1c3f0801a81c701cc05081bf01520374a0e81bb091e11ac92b87dd09fe32ba02bc65d2816004c080936b0e321c4ca878477208e008c28d83ef09a2168c02b40dd8cba0ee4a05828b283a20644c5835f262606548a690f5296502a60df80dd084e06fc06f80a101ba0f6c29f80730152196c240807b077203e4084810303b603f429486450242038c04384890c72415c5d3412187d6029c239812081fb1db436b8a030d9503e606f80a910324f0c1af8d792832065410a81210c264aac1b285dd0c8a021c071c2091f3103760df853f0142037407c80fd0f220cdc07140fd833e14fc29a814508ce03f44c4414581be179a07ec1090206076c24f80a729a903e606e81bf0a7e01cc05080a900f620644c587dd0a7203f4294854301f2322207ec52901f9037605080dd0306155c4138819069602940af819c81bb02840df853f00e602a429489bd0fba14e406f80fd01ba05140b640dd837e14fc03980a1015226f43ee853901ba14a407e94190c8a037c24f8155028b03940848103037605140ed93f682ab4f0c1af919b032a0854090861304024aac1b7827f02f61c840aa821e82f74c0c1ad866911a2285c363923082430fac267923d00ad03f607e8a7a81bb1db441740a98152474433690c7021a500c9b88d5501be03740c0817b267a007409094d10f22061479d92a2830b14d41f584cf099600ac20594c082430ee40cf876d02421bfc3828399099e0fbc5a1416da78635e20aac3e9099d04860908579260504862bc888882035344a08828081fb01cc1bd890121c103d676984dd1f5d02be27f8cc081470d2408d40a18142028c05781c1192102be0df80af0a7224743ee40af8142028c07a81bf0142028c05788f10382507464740a3814602840df80fd152e2e84294905717f903f648e80a300f60de405081bf0fba14e407e8a4f16ca14a41cf822d283a2eba07ec539151214a44789057283a2fea07ac1c1171d028e0508cc9014602840df81c1171e4e4c3ee8539037e028405180af1a9623c441f8c8e81474e4c05081bf0fba14e40519515047214a482a839d26e2318a051c0a1037e0c946a58a8901462e0c33e8bae814714a482a88f1073a3182050c1bf014207044c580e501ea028c6f5891d194a0a2c3a640f5837e02844c580e506fa03d403d891d275a37ac3f0884501fa11b46078b6d0c9e0a2c60640fd94be259c52940f986f2221444687e10f5a11b426140f5a72602860df80a0815f070453e40a3a72601ea050c1c1117101ce29480f905ce01cc03a807b09f62bcc1738073015e03d40b680a301f2028403d833915c60e7c57c927715f9028e05180f98a5203e407a810105ce01cc03a84fb09fe02bc0b683a7014214e426a8b9701fa4ccc19c823102ce06d43f6905b118a210c4b38227191503f61d3812103ae41b443a86b701fa31e43818c8e82430e9c64d8cbd12ce428405688430292416c5de410185ce01cc07a889281fb259c40682cc81f30b9c039816d074e028403a853909aa03e4599870902ce06d427f905b108603f487282c917163c1c99940fd871a18c207cc0af05ce01cc0b683a7014201d429c807b0a7e03d407c9333171a0df40e5823102ce25b207cc4fb09aa0b245d988cb170503d61ac80a0815f0b9c0398075014213ec27f86d9072a15bc3b689330e66471c3b4836920ba) (q (ReplayFast.packedGroup 6 0x3b1492c410998ee13fc641406380124a1c03140fda576199446e4063838a322407e806317e9040e1c1888510962232080c2d912c1018e1d38063015a0df41e190a11086052447940ff9902156464140e9958e3cac562406380c632ba071c3a50742312a031c009250e071403180e305ce13fc3d440e381fa14ec03185290012028408880ff17c6328c4db83a709062b74280854301d603a46488883110a416c0da816709ce32940718c4b240a32648ba8717138a1d4a07fc0fd00c603fc4778c4481ff0df407e853b00c614a427f850101fe08ac3fe40ff981a2ff460184831e56150c2d48bda80c7018c27f807480c7322461880fd074214ec1be8529014204442e9942518be241c1a48845052a47a48e287e100c605a405b9355029e27bc14f40fd837e2bea07dcf85028103e6384884d0cc619a43638e270299038e1cb8535079618cc1cb85ce81c314bc0ab40dd873e0ad206ac1a10dc1034644c8bcc81430a0c050407585ce01d2066c0d50e9d023e1d1832a81130e5c636405786de22ea012c77111f9004e01e81ea8013023c0508013001200940448057157214ec2948073149a2e9c5d58b750912150c44287e1118a22ac9aa906d02921adc1e384cf0b161de448540a18012028429d80cd01a223c4a548cda81a3015c54880cd80120094054c77913d9028e4d78f148143023c0098af90026022402b8a3723322bf2044c00911be00960448ba1001252a405480a10112015c0128bc30a76149452980a32759009604480250153028429d8525011200241dd80cd038a37f41da93ad0fc213ec4428a05176d028e24487cc814302240098ab881130024a5480890142004c579853b11e2331a050c08900ae2a22044c08f0112028c29d80a1015203446f588f119f9034603988f1188902a604480730142015c53940a38112015c0098073014228e40518deb1621028e56c919915a902860448057001237f427d88648113023c05180a100260224587853b154242b2044c0a30112004c0508afa8147015c54880a180ae002405080a3011202a46fe852525be1f7c27d905b1e923002054d4e30011028e02b80090142004c05184fb1bfa2c12051c009002623c429c8dfd15e902861978008811f52a400440898a7623c202bc1c5001101162049159092100ae27d8cea804b01cc5be401586920a52004c045004a3224039801501120024072802500ae03fc04780a10a7614a43ba88db27aa0e6c0db87ed0fe21f8441081a9034e311c5c68bdf0272322a00ac00901ca009402b80ff011e028424b853503f200544e5876f13c6456c01585cd0b8206cc1d840a18a7601cc06e87df20b606dc1cd83a727aa1dd45f1408f804a023a02bc025190e00240098025014203ec07b807301fe2b8c29d80e517be0e9c0db87ed0fc203740ed88c5171a22c464580fd1911011600982bc804b004c29f81cb06fa0024072906100262ae4009800900ae03fc022802500262bea012c31b004a2b0c46d839f15b6028c57e405780262ae4009800900e62b4407f8057108a1f8482693ad02922be457980d101fa2bea012c025108a241c4b380e2804b0df43f080a9209a4eb45628b03073e009432a40a98fc2351c9d68b0281432e34571853b14f618e48564009802614fc00481ca804b0bcc08d400981420024012849701e23222012c0090142009407080a881e319748fe8eb70eea1c2c2f892f30d25038603980e1092e0b140788b7517524b1c46d8ba312222e02078c65d23fa3adc29483a112ce428442281490de6132c26685a10e16337a070c3a111322d8c5fa801511b62fdc0518bd48153004c004802506fa14a40398ac315a22ae4114826d12ce42844218845118a0b1457e87350eca1d02012c00901420edc32f802525d60b2c13e84971d6e47f405480ad01c204ca054c3b725d611f404181db23fa3adc8e891cd20f6208c44083ef099500260048c8701f202a400480a1171a14ec0398bdf074e04040568c89020603c46454103982e1b5c3b68291263e188c4158b3482030fb463b862f09fe322c6418635191103f62ee836101f903e60048c87015200245c680f919064b1464440f98a7613fc6448c77015a474486387090eda311c64583a501e3249445840cba40a311a057c7a510b102a6004808f80262b8a004c0af174e0284054808f015e00245f98967199e210c82d904b02ce0422004c37d074214ec088807309fe2fcc4b386ed214230bc4f48843108a122c0a7905b034a21ac82581b701960022057c08f0152028405780cd01f214ec088891112722d8c5d48b8105da24b45d540af814202a41d082e922ca1bb485088430906052482d904b02ce02bc4a98481195232c4253925709ea1a246db85350ff21332057d04b02ce48144a98caf196224b4626408f8152028404781010206048405780f118ce156462840f19e56333a057c41901e24fbc0578f2b18e103c629f80f082430df429d8349052a059c6678109a70a336a081c073185d0406039853f185e244466d93ef01e34e9462e40af815e33d2047c0a9014212d429f808f019a03c49d28d5123a22e8c37a8569170103e607c8559174503e63768483173103c625a808f218e1db45d440cd80e62dd2047c37d0a520ab41d0853b022205448b286ed2142210c4228483029e052c82d87e1102e412c0db8f5700c6) (ReplayFast.packedGroup 6 0x2457b410980124d842979277157a2ed45b4894105e1024e00481c7027e041c0848cf319f21dd40df8b0d11da00241d08775027e310c0498c6f065a0b540b892050dea1fbc541882d0652082c14793d0821300240e3810706fe06fc0858cf1187e2c2429e891118d61c24084884d0cc619a4363872f1c4e1e7c2fc8b57069e3e7c26f8294821300240848c3e821700240e38c2d0012041c3ba81c70e6a0f7447690c7174a062462d41099bd63392083c1c70207002466b40f9801204fc66c40f3801230b2077c2e91865036e056860c81ab164c62740c5876e19b408592ea81531d6c061888081270024108407b93862c4203cc009190901ce0048b4880df002464f405f80120c7202bc419012500ae29e8e82802b23143f0838b1a3241b48f68a9f0192161c409400b86f211b2004c06f0056015c00480730726005400580a9024a01ea004c02b0012035403d400980be01bc015800900f218dc06280f315a101e600480db00562264077810301f201bc01580db14da149c1bf8078820700ac44c800901b603bc5358ad710fa040a07ccad110fa30ca077c00900de00ac02b8a650a522b3c3d784810c3a306a06dc30900de00ac3b789cb0d2a18ec1cb80db0e1a03ba037c0f900de01cc86480a881f3017c004806f005603e453480c507ae432456a40f980be002407c83090a7201bc06281070056015c29f90c9274a28c433e8acc820f0c2429c802b01f214a4062806f00ae14fc1d0810306fe2fac1169205274a298a081c3d714d903e602f80c500de00ac00487f301f2432456840f9805603ce1eb8a6a818b00ac02b80c5159e01bc06ad0c90011031602f805703560af2048c39325061192037c05f005601ec048402b815200aca0e80a901aa0de402b801500120c2429c802b219214a40378735018a03cc0848bf30fa20e7c42188450206195485088290fc2351c0b186bb0d720bcc0a7814b115603e440780c918ba09c4083410980ae005454740f3818a015c00a8009061213ec66340c580de1cd4294800921920de402b8015061214e401580c501e6296c1cf87d10ffa195483b90a1108621141ed86bb0d720be41798625029e052c41480f9101e163c1378107811e137c3f540f380ae005400483090a72031427d8a8880df0024015889119ba015c00a8009061214e41bc802b11224324294806f073e2fda06ac0a900ae0054004830901aa13ec01583830a52432429c8c8714f612246408bdf133e150c54e8883110a18a431288290fc223146a3935511561d040a7814b05e6032435c80f3188e0e8c04787eb0df205cc4df40f38012015c00a800b01f2042206ac057001200ac4488c8a818b149c24488f50a8501e618485390eea4f5430e839b09024382037c22d152500ae02f802b0122002402b8c8906f201e408e852900de14d41bb80c5111a1eb4483846d05ce317c06a8bf48057024402b8079023a01bc079828b005503ce02b8079023a14a433780c5110a1f849d68cc881ab09d49ed83970772067c40c80d51c56041c473875901e653aa054c05f0123015c15e407980160022037c06f00ae0054004807915220f5c8648afa80df01e466f8057002a0024005811d05062a445fa8539070a149c39a839f0fa208b4421884510923ce4a8690e70fc21aec35c90a1035207540a7814b05e6032408c8115101e09c431688a1104a223c3c9883d07fa085c26b806e80f3322402bc05f01520024005838f107e4744336809100f2015c51d40a992ea0704054412187461faa054c0090152277c5fa40a9824202a400489df29522bec34f8cda824300244ef805f152102a65fb80090242017c0058865015214a44568afc824300244ef805f155502a6a5484fb19fa02a4676411b8b8a0d1207fc7330e62206ca1b9435047616140ce40e987060b9c0ef87e323de01d2065c7070e610286093817680eb0bf49aa406386c64cc202fc1c5002b0024943801500c601d402f804503f9017e0318075002a03a429d8529001212d409c889101f2032c2a18c8b071602843f687f10fc22314405948320da1d0c5ef8c87133e052435b86230c4a19dc1d384cf04f20fa410f872f0c06285c59a84a92696017c60b40cb9106416c050c0cb01fd01d600a80e90a76018c29480090142048408d84d500ea0f740978543110a23144ee412f87da321a050c01501d2018c29480a107da046c3d88c47124e4e1208dc0150211028600a8139190d005608d80e90a76018c050811102421bb409c8015025e0504022814d09f637ac03a8c2a829b274c1768bec8283332c27d804519a504be120814d025e32b200ac0e902721bb409083a106fa018c088814101423e14120814d002a30ba0a6c53b090632c44e082ec802b0df429d8cad09fe333c3d8938518ba059c00a4145a4323e420a0d0a1078605244528842825f1404663405f8e6a351c17982fb101e094c12a826f00be083c4b8411ba50e0022074c009250e06fc57181bf025e03a45618af305261f42074c063001206fc097813901d22b0c08d87d110762b4208dc39f0a52002417387d12142543483b884502921adc311918d099e09e43f183e9043e4d72074c52902363e142588845110a150c29c80e9120e2b42074c4b50fa203a4560413980120f74031412f837e2bf4090c0631122002208dc0090fc223148c6904d20da))))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c06381ef142642c48bd414599b603ac06e8c2f01f351443bb80f881bb0b9c0a280dd01d505166178cdb022a0d240a1cc5d1ce603aa08ac0eb0392051461780eb190e39cc62e81150286331a0a2c145029b07240754145990e03ac2a88cdd0a5e0e2c7398c5d073a045466383bd108a1f8446294831a3205240e384bb0972031c5478745019e188c5d3814522f5050e0758b41275a0bfc66e87e10d6e211493a861f174d0456643811501d605440e38a8e822b0534617811515f2050c4888cce829b03ac1ce837d0dbe3dd4667814d23050546075839d06920d346178b4b02c2154436f8cdd142614bc82a8ba6829b416c075920501f5050e0758531094e34cc617814319ba1cd4346938517e6059c14c4143867e06545114115838603aa07dc1c315f103e6329868281bb072464340d79fae050c7e7401f833e04fc0d440058abe52ea000c005003e0dcc1b380010c4647c2066c187022902e602f8252813f210c40e80dc813304fc3c8409180a206fc0e2813f02220a0c9438099013e052404880b900f200240858565040214f4902822305020bb411640b9819a2654022824901f6067410689a2813f01e4163810a813306fc94382cd00120df49a2813f04c6014404c82cd06fa06fc943800920da47b435b86231a360a4c41d83c0813301440e2813f05b20ecc4c987130e3209541c9906d23da1adc311830f04f225aa028c1c500f204fc04f81bf028202e40df813f013e05041d081b3019a071403a809900a2125c253824b0ae2059c0c5817f039a088c099890701ca4de205cc13f03660e0c1d08d650421027e06681c500ea026402881bf027e14bc1bf809f01720ad4a0788cf0f5a509414a8213078102e60e28075013e0dfc0288497037e033412581670316268c14a821301ae0f04099884301ca416c0d881ea813f0f74028c1c501a602e409f826b03a630bc0a6852f037e077c06682c71bd605240a985590f62027c0a8819d14ba243c4d186b700a102e607c852f038a06fc943810b02220a0c03c80f304520b1c05c82f92a19092e253824a841b035c993412b82ae0834113409f819a0266124809f134612bc04f8099033604ac95a85b305a20d8c36782a685a30d8ca3542c7858e03e2166c1c500f10b2624b8a2e858f1beca4142c583fa481411342c1889601241fb42bf851207b20d6c4bb035a43cc11d4261897609820c6c42d213e21a200ac015107900e625385330dee0f3c0c685210c3200e4440870d0ec617248cb400980124d8209fc009027d0af60048852856b002448b42ab801210da003c009000d0a7e00488148537002414d42138012084a14ac00926490a4e004938c852300249e8428f80120aaa146c00910f50a1e0048c64850300244c8427f8012250213ec00916d109c60048ac884df0024605426b801233e2131c00919f509560048cd884a7002454642418012140a11dc0090a0908e6004850884630024285422d80122f62115c00918b5089e0048c4884470024637421f80122bfa10bc009191908460048ce8841f00245da4201801233320fec009192907e60048cf283ef002456f41f380122b4a0f8c00915c907ae0048b0a83bf002458441d7801232820e9c009193906f60048b7a8377002461d41b7801230620d9c009188506a60048a50834f00245c2419f80122f020c9c009157906460048ba4831300245c9418580122eb20c0c009177d05ee0048b1482db0024558416980122cc20b2c009166d058e0048b5a82b300245ac415780122f820aac0091811054e0048ce482a30024635414d801233da0a0c0091619048e0048caa817702ec09189448033006422f9052827300240e38ca0825f14cc3c1854c824f17dc3bb812f097a0eb409381c714f5049e09381390c0617dc0978e730bd6049411a81c724f629c2093c12f024d04e62fb812f024a071c52d412f827204bc2fb81250eee12f41d68bde827304e40978e730bd6180c2fb8125046a1ddc25e83ad06aa3d7209cc12f1ce61ddc2fb84bd075a311a097c3bb0eee12344a18517025e0f142228478825f250c28a81110bee04947398777097a25bc1dc811d07c6528c49a91af043e1d842229046824f180c0e38a3e824b1ddc09283b70ecd049647592bc822b07bc1c9908309a63bfa084c077082d041e0048bf081d7002466a40e98b32097430440d380f201d60e380f90012071c6168107038e06fc049811100ea4a1c004932501a60d2456f82e91709034e004886d01722af203ac1bf038e041c0498111021200241419325022201d405c8979268502e6297837f0e6a12cc8f494f30f96210c42286b90d76189440e81d50fc2520c0a5814f05e620dc05c80d30f7e1e4c3ca888f01d6193424d4075801237ac297932506fe1cd45648adf15fe1f441a482d5121e2974421884523d2077c35b8829248202e403a80e90292053c3f580ab26c5041e0048093037e071c088810712ee30ec569853d05d20bb45bd928701a1041e0048107037e024c33781c7027e04449d281090012213433486630c9619bc09f93a526c20ecc3848111021637ac08a834f1a8e21143e88bf916421b1c71380ab03e61e7a08ac52f05060dfc39a84b323d253cc3e58843108a031c3118625103a07543f094830296053c179883704d602e415380d306c61efc1a087930f2a082c07582b68217) (ReplayFast.packedGroup 6 0x61620f810c82b7106c086412b88720432082c433021903ee2d8820281f30e849d140f7808a144a01cc771007103be21c823080eb0eec03a40c580220312050c13101410196032821081d7165c16040cb8aa20a2a05fc3790349027e1738208804f04740138864811310a408640459bfa03dc022864106da1c1c3418d7303c6027c0fd8089182e322c6f58c808113027c0fd92c70112031a04fc0450eee344a044c045038e1adc022864106da1c1c3418d7303c61ddc359839b1ce603dc0cc80cb054e049c2ca85230a8e04341f8950d20de29b454c82ff14f101160d4804502b5014618d876d000d011696280f700a24b1c6fe809f02ae06240df81f101ee06dc09f81d701121c1c063862b050a02ac0228f991b3e02fc086842f0cb245247c8409f820e06fc004813f01de067c13680eb044626d432c820b0c96027c92a40ef811202ac07b870701de06f407c80bf0692069a07ccf2b1bd60612077c089037e002407b80eb01de03e40f9852b043d03e607c82e9018d03e63ba92d681df06fc9638f2b018e0ba40fb40eb811202ac07b813f037e1c1c18c80bf069207cc96380ef018d02fe7cf8d9f05563e4c862825f042a162c086842f1f2102260df813f01ee37f4408829f01d602248ab80bf04de14bc13e92790c5603e205fc0f7027e02248ab8811017e0414079826d1bfa06fc40880eb01ee0a7c1df8843017e04fc07d8291044634b4920410582f649ec0d340fb922a03e696380c6811337f40df881101d602fc09f80f703ae089c0b28157031206dc09582d51eba061c04440f781f202e46fe80f900f237f407c80f7020a52e417281bf0122031c075828b03221f0c12a40f781f203dc02280b881ef03dc6fe80f9059e1dd41458d5081ef03e4167810d02920a2ca288dfd0e0e1354a5c80b9037e03ac11482d90cae1c9c07b88d10bf2165c07d82d7032e265c1118b47044d03de3b592db06d20d843fd866101ee159a16cc0f901722654a2887070e5e1b748fc88d10ace107408f422981f202e40488161059e1dd4086828b28a21c1c14d87990c8a08a439786dd11a21dac1b593410046104c50881970da908a6a2887070e4e08a43b5836906c20dac330892b2682143a114c46904510b5e95c84291f890b3ea28870711820b3c1b4836111a2198439542d38eae42243a842d18e02283a166c4dd09b63b6a15cced109be3ee215ac697151e09ae7e0826b1f8219d433b8fd085530434278860f0da9047e08f845702190a2e09f80b884533ea420d8fb2836301dc23181e3082d05be182881082d70244129414588aa051408641238326024405c410d8246043463b41238392048a086c123038e32bc0b5810d02de048a0b5c10d073e0df41e1884320b62a0411481b0821b2f9c0868123130632c2086c52f02464afc08683a102d649dc063410d8246071c0b58123257e04345778a3505164664578428b9306048a086c10d024505ae1458aed024605ac08883bb05520474987884320b648146268e73195d0aa6091868d195d05ae091898302d62a1c9438b9e82d7048c95f8a8102d64a1c5cd416b95020a2c943816b156d04368638d55021a19b48e8854b25450a9e39686150e610a2e0e18122845314bc658850d024608a40e18aec8453048c949898317cd06c642287e102223d5c0d88891195d06d615c8a66819f2a240678ba0836308a45cc416f8386071c658877706fa0e7c3e8884315022bb482d80e7005606c4347886482d70ba45cc403785d20036297853d07420dfc39a93e107862d1c79c950d10862114312905b03aa1f840da8d1902de05ac05b8037001a139c3d0879b005609cc22d880f10721a9417982d684ef0fd439e83f28407218c123889e83d701d40e54187870a1cd413681e1291505fe0bf8779020505fe0bf94a9000d05fe0e2825282ab1e1c4b940ff81fe30c454a83a119924eb43f08845263103fe0e482b481131dd4063404d84aa0aa406380ff00be05541cb804d0f124fd4044404d81fe01cc07f80c70552095402f811102aa18ec02682a50666488c0c3404d853e18ec1cb949f009a1b0c151823304ee2514552404d872e01343b789b282ab017c088807301e6037c0bf819112b23ccc9178203254103fe14582550552031c876878907a6017c0aa85ff0d2a03fa0aac2a9018e095414590ed02aa1e240bf86a682ab0aa40638255051643b41c88789079a0dac1e981110c760a9ca4f914702aa394407381ea8517031c1458254858f05c40fc42a984aa0a6609f8252852706a40e542819d0e19dc744426384c62d7213ccf051e2d09ae7e486731f95098e5a986bd1655092e0638b4f0c562c4a124cf991e3209347e44229819e2a02109d0eb11290806100894a842316dc8f2420d819e2e32100ceb300a64eaa0f1c5312181077e2f4853683a730c41a48c5e831b12e40c641cd837e094a0d4c91d0386040a0c3c079020e49ec115417f819e06420a9c1b7042e37ac0eb4151816624bc20a8478829b06dc11381e3042d05160a28435086610846e341458e7610e4212901e828723ec7f6411586c20aa207dc16502c600245a340eb852a055c1d381f081bb071c04840c781d605340e38cdb028603ac5478145199e336c64380fb01d603746178115069a2d2c1ce855119ba14bc1be92050a7a05c43f693a30fc223140a492df1a32)) (q (ReplayFast.packedGroup 6 0x476c25a80fa806301846c480cf01023ac4018808b00c2362402e843d08823c4401a832900ae3c743dc85950e46437c1ac8158811701846c481f3034a04340148f151e263c44343920f08d6465478d8df11c624ffc01780b70226023477e87b3056203b2018c0611b12022c734830500c236240f485fb00621104067403180c236240408eb100ba00c4789843d1e2200d419480571e3a1ee486f823106b212d414540a180c236240408eb100ba3c4c26e82d281170184a2b808180c236240408f11021a00d406c80fa8103028478b80611b12165c045821503e6069478a8f1310e211ac0408df11c6221cc26a808d21d61ee425a90df0475022e0508f1700c236240d8823d00c236240f981a501163c5478991250926125c129421581423c5c0308d89036310f4067c0311e2502860308d89025617540508f1108a6047c06781b1220622743dd80611b1210c402d846b1c6106c60308ff6819f1754030811f1b1204ac22985ab061d02860308d890256175405084c71cd200c4789843b1e2a06c477e92631546033c3dd857f113a3c64108866f042a09e20d8c0611b1204ac05080311e2610ec78a85a10baa3c3c134825121ae3c7c2d681b10bbe08442bf866f04f23c6410ad1d31e4106c60308d8904a204ac0188f1308763c5444d889d21be1eec0779305096a046477a804f1be102860308d890256175478e858101423c4c21d80811e1e09a412880cf1dfa08bc19e81778e5e2d32067c0611b1204ac2d8834f0bbd028603080311b11018606780a1087e3c4c2258f170b5e01840bb40d989720d2a050cf1100c2033c0508f1301b205de19b8061043e033a06cc0cf01b23c44050844f1e2616f477e825b03320c44a6981768143033c2228f1703360a3c734406189aa028403040fb84624274142406181b213540bb8f15019e01847898445087e11d478b8f111e3609e42d5842b0ac237c206cc0cf089a110c2248f171e263c441478e6901b2033c2268f1708923c442218f130b5e0a3c73481971d6208e4035832c81b313740cb8eb0819f033c789819f1e2e056c8558f10819f349c06c8f1508d23c6c07d849308d638c40988f1104063c5c8e485c309aa033c3028609047a096c77e82cb0562019440290df136a08ec25b84b91e3a39a45ea8723032e0f22067c0d91e2a118c69380fb02623c441018f172392078c24a85930b2a3c7425b81b1008637c415280ce8363349c06c8f1501f604c478882031e2e165478e84b708c647240f1846b1c6212542348f1b00ee02cc6f285f91dfa0b2c1588bfc826301240d840fb81b23c5409880fb1e2e036478a8309093d03ee03b80fb082e135406c8f1508d23c6c1018f110092436c78c8671018e125c35f80b3096a08f411d90e30bb503ee06c8f1508d23c6c2e185d11e2e3bf410181991e223ac486d8f190afe19c407d8f0e83630fd435f855f0361036604481051e22216c78b406189ba06647584031834a0c74018823d06560cfa018c0311d62137419f4031868206540308e690062015c3dc90df042a036478e84bb046108560308e690062015c3d9910d0429036618e8085061608a478880d907f6051439187b320ce0c5ca6884d5067d0c5e18c833d062d0d663548723046212d446486e8868308a47888447091a0d0210aceb109ba08521aacf4b09e50d0619f84dd1d620c740428f171e1e09a412890d702b23bf41a0834f913a1eec551834b832a39a21a0c88b1e3a1c84790433f80c20b4a19bc85f21be08e2199c5af065f08e4196ce3904d90b4e11c886f221a0852145c6a9051642e2114c31d07f602141ef845304521c8c196422987f602141ef84530b8211441148499006a0184197823d0bf63e3c02b8f1d0f661ee4354910d21be008c199826d048216d425a8f1b055e185c299875b05a50cce26a84dd0e3e3ac419e9452865f0fec04283df08a63974196cf1d065312dc890885521be08c2114c3fb010a0f7c229803500c208a4427885510b2443486f87bd229e015c10c8f1f047a1704194832d1c7e3c7425b8230865b0fec04283df08a644348a78f1f047a114403086871e3616d4136832b89ba3ac486b8cba865317f4392800684530fec04283df08a6448478e82290e460c761558f1e84530fec04283df08a6448478e8451045208f4184831c85170a2c377431d8b2a181c72e856b1e3e136c8a7885f21be090425a92e505161ba2114c03500c2015c3d9910d229e3c7c79082290b6a37e218bd18b1df90c462da85bd1e36141c77e430f88d23c6a184c6911e410c16095810d1e2e22fc78842ff9912032c60b42fda08240e433a90448287238426e814285e7072412942f185ee30c20d3c7330e620bac34d417b834e0d340bd42ed8312069c10783e5032505b60c4820f27c2064a0b1c17b02c60594174816c85d71aa427742e78346068446b42e5809209da171c04907e60b76298885c85b7022480a42d99f4e056c7d842d7833e3e8a137d37504dd0b3e08280891f4d0b067a9815b1ea10a9e816815b20390a4620c85d8848310641204239883208e2142c41907c108c620c823084db106420242298832100a10fc41907fd085620c8400842310642a7410d885e0432104c5d70219080e216810c8117022c08641fb890e04320f9c435021906f627e810c834b1094086419f884604320c3c4210219) (q (ReplayFast.packedGroup 6 0xbcc53d402784a6009c7398a90804f29c45488027151e06c45338167146e238c12980cb008a2a4c54582e90a7a05c452688f701f2296c0a493b5024906c61798a7b1522059c51b82531ce6011453889111515009e0d88a3702ae094c01388c91525009e0d88a3704a64afc52d94a914f62a4402280270e6a214452681b301ca24120d9c3a7052e48b20d8c3b9127a094a0d3c3a10b71061677b84df2059060e34e81a682eb260401a860c82cf070c1294157892652a424b91ea8013002402282868233042c08c822a827709c408c822c825b04b404482031f7904b67d281051f4d04660e0800a820f52a404981070395024e09687390122024c081877522b64f5409d82c906d20d842ff82af1225024ea548119020e19bc0058093044e07c410b81fd294a06da09dc49703b104b6337804d076604b414693d4825b19bc02683bb001504660228102820f507408140dd808a1e42015c02b006a313a066c2cd057102561ea808a810f438c148406783f6031a01ac0350b263f5c0668087006a16642cb85950bf617e411e80dd027604b400181191f7603643fb806704b6419c8868f5d012a041c7ee412d810e17e401a80cd0bf616542cb859901ba16642cb80031ca20364096860102d2383a09dc0350b2e3eb206ec46b08d2037412d81359f5a04ce0868dac81bb08f44e88fad1eba04cc7ec85b700ca037410d91cd0642396a099c80321e20466001813b1fb5041e2af85632316461c09a40dd8b6e01948c48e2c819b00d47d04087806a04647e3403582ea152c01a40419eee485a01ac1750b2a164c08c85990b2e17d42fd85f90afa033401a802f020e02ac0438fbe806b03742fd85950b2e04642cc857d006a17e42c98175019a041c68d8b66806b0a0c2be85fb0b2a165c2cc811902ea3c542af8eb30a623ca426784c902ae43648e4921702ce11ec3ad90d920f6472401a8f6f202236f42dd8321053900d686c907b2392010408681331b9e365c01a8d8482af0cc43004133a1b211ec8e4875b1ba103360c182830efe041c11e80cd022204cc15d81a91992322457d8cdf01c2289a099c1bd199103360888f151d663ca426781950336059c0668133221641ec828891b0fee0164a4f847b20ce1d6c0ab80951601060e08880df01462ea20bac5f9020505a61448ba882cf3f840868db282af3d8c7c08ec71f060c8c8f040338066487c904415380820f9a0a1cf9102b63e4a09ac06d080d04ce0998dbd034a4002099c10d02b6371208cc1190bea031a08cc5f90206071c2fd85f903f62a42083c7711c6d0346a6b83132a22182a066cf151d7201046de40b9817243ac02840b98a620a4a028c051202607cc6e14051811204346e9402b8d0a1832006c70f2565002e08180098012002c006802b018e06fc0f8928b02ae2ccc02281fd0a7a01440eb870903fe06fc0f883a7015603340c4892510e900ae006804501a50036028800903ae01140fe8709017206dc0e5832510324c0c0c1937702ae039423a864b04160adc40f8d470285002e0048051253e236c2518152801301140048e4d253e128c0f5400986fa014438480450012094c05c811d001a09bc0d9800b0056210c0a0881d10324c0c9bb80e5262d00360048045023a02e4945870903962064981818326ee039423a864b041600341cf8106801b14bc1be83c32a1a210c422881d0fc20adca4180d105f2050a004d28b00a2011418c81bf01a62ccc0b38117018e06fc00480d3001a1f0c091400d86fa4b2c1748845001a42ec107411780120df40a087a703f1014609f805104a503be32280ed85363f5a06ccfad1f7606146d640cf828a152c02bc057034a37240959026814306940ad8da0812f0b6410182d6811b3b7426e8fba81170784001407180e20512040d48d1c6501766ec82031b85015e6ec819f1b91012e1868651139100d625b83270b761bf43d588b68063202443b402f805e07cc0448da0805f36940868fa4800701846c480811d623c3c018826900060c6418f8efd215e033a001c0611b123c3c0188f1704a204ac13480811d6201740018057005e1234039402f81023ac40188f171e1e1ecc83388631dfa01846c4812b0f72437c11c84dd1e2609a48e090af01de12d412887bb113a08440258f15023e19dc13c8f1908ea199c2ce930b026607746bc8a42800701846c48f0f00623c5c128812b01023ac402e8003005e00d46f88f1101061374789843b1e2a022c07784b526163c6433b8211112e226c44e87d510661eec0ba835306a24c141bc811727c1022e02e812b01061364128886f10ee1f543de883502ea4c141a98351022e2ca2041d1bb0471012e0308d891e1e00c478b825102560204758805d1e3e2184191823910de21dc3ea87bd02f2000c02b40319e1e01846c480811d6201740188f1f10c20aac1918f13011608e421e844110de21dc7888f1520ce1f543de8035012e3e340bc82191dfa39a409a8119022e020c6f88e3100960aca045c0611b12020475880311e3e0aac7898f0f064607cc0868f151e22483c2358df11c62044c0458efd04be0d14122912502d2127451e408ba0f645d487540319e1e01846c48031047a091477e808b034a04347898f1127fe4652045c0611b123c3c01882451dfa08f42e08d2717d2028421e90af23823c4419d803506523c742ca86a9164a) (ReplayFast.packedGroup 6 0x5fc03c800704a602ac004916d0126031c1748190800b001c12981c5000a013404980c7000e0a6400f87350a5e01cc03f933302c601bc10b81f1044e07f40c484a1074a05c429e88750c56230c045905b107a42bc0dc845901ca19b423f4073800a007c026800704a601d414f81b702ca053407b809505d9001600382530122024c003829900e60a6c0048093000e0a6404582350466157c002800f040a0922045c0090126031c00382530aee364c0568b3904123f2203fc007250e094a01ac60d006a1812004c11900110166304803380761654396400b820e02847d14009800e094c0e28009218e0024049800704a6026439291d08013002c00480f70b8a024c00382530532431486a807f0066026439280cd03f2044410740338126001c077400b8012022c12c8035047a15b42e28093000e094c14c80450016181404c90c521aa10446d68fa100b201fc0019257055e00cc7ed408b81ee0024049800704a60a6491f808b008a040c04c80ec8117007c037807982220622037c093018e0134037817b05d20af2037c04d052a024c063886d05d9002e049800704a6011404c80fc8013001c129809100de0024049800704a602ac06d400980de002400380ab04a500260bf806f001601148e490cb000e094c0498003018e013414c816300120a7c056933301d601e2004c093018e001c14c804d02c601bc00580452392432c0f282ed01163e843938f9f1f26002426d8197062606ea037c06f023305fc00541178126001c08b825280df001c1298091012605fc003825300de045e04c80ef853203ba037c17f00de001c12980450217042c08c8091022d04660268007053205041638222822f001c14c8b970216094c02280d30126031c0268111024605b413e818904fe06bc47b410b800e094c02280d3009a024c063810b0222048c07b827d031209fc107853d11ed042e02680070532094c08b813880133e7c766899709be0022037c17f000e094c085806f250e046400f8111030104660038253250e024c0bf8099009a0edc063829901fa05d475e85992936058a037c09302fe001c129810b013201bc07e80350b32526c0ac406f800e094c03a806e821705fc022801f0216044604980c7009a21d4461905b02220b140f841118126031c02682950f85042e0038253250e064200fc04d000e0a6412981410272088c0fc853d02e24a1c0d3801e81fb0edc07e4107814204346d141038126001c14c94c48127041c081800704a60ce4049410782060114003825302fe034a07bc00702d503ce1ab807481e3414400791b681bb0694814408f800615dc855808f011223fc7ca408f9f2208fc7a84079828608fc160404d839a001e00394a90099017e2478a14809b040c03c8007020e236c003941d011e001c18d8111008a2194337804d06fe037402f829f077a210c82d810701e2481408540f1800e0c6c088804510ca07dc0ab853d2456039407840dd87420e7c1ce813b1a964a7c0fb408f800e1dd408881cb000e041c2ff87311ff60c5200acf9505ee3f0a003c17f00f2017c07983bb0222072c0d58119000e0eec07b80dd02220df41a494d9108a1f8446288431052031c1ce82d50576095439a906d23da4664a418d1903aa203c312814f0296032400a82730f3a1e842ae81730df221e200ac7e11a320324a41814b029e231483686bb0d7214bc39a882905aa023c09084e30df2138400a40f7800e1db408140d18b3a01f205cd04f1a3101c625784f2808f0f1c68c400d83160c04006402b872e49cc3ab88e70d52283a00dc3d9078e381c1018e02801b062c00d835d297203dc0c5802b0e1e13d428e8063003608740068903025e0b444da87d31e56011c0388d3512fd01c6397811f04ae1cbc37882a4808f062c00d821d005e062c07b802b001a240c097801b1e5605a4052804702de1914013891900ce028a015c02b003601c4024812c80e301c400d802b009203dc021804703360294795818b02361a2c3c382a501a204fa038c01b0056012407b8043008e066c0528f2b02d2062c2a686c50a6652e438e80710c16164c152813e80e301c411b878d03ad01c632481c11246098a015c01b01ee07240b4818b0056153410e80b88057006c0c5802b00e106866bc82b4831f063c0f9812b2061063e6eb81051b9d00ae0c58f2b0056046c109802e80e3087408f401b81ee062c0c78f4b0036493420a870f27d2508c0158070803752e40c785151e56146c00d8169031606848dc89b50e1e06746f2872f117a04b20d0c18f095e007407b8f4b095a146c79581690352062c0d0802b0236150423d8d1d0186519401741a380c23f3474582671f39068679583f30259063e0c589a1037e063c0d181a1003907668188203201d075e5b380671d4e404c1479032838340fc0829036837f3cac1f98fc701123eb205cc0b9023d063e07b818b09ea13cc4d08f2b0a9246941f9845f003a063c0cd802e82d3071c07b413f80c204fc0df808902d238120dfc6491f560bc47c8413f9f5202247df40f7827e05fc07b413f82fe04fc149411b8c1a00d408d41b3a056056c80d405d80ba04ac08690168237049408d8604836312ec85440ff81fe01ea061c02b0d16030c0ef41679fce03ac7ef41258c1a00d430740f9a4da047a065c0cb1ada04ac68240cb83e604146834027804e)))) (q (q (ReplayFast.packedGroup 6 0x42bca988923168901ee1018089035e005478a807b1d45016603a80210112040c00c8077000202cc021800d215e54c40cd81af0332170c02c80151e2a01ec7328e7d010b0c7c11f8b2e80f7022425c82f500f637fc15f8f7e80f708fc5a2407580420224081801900ee00040598043001a42bca98819b033201d42e18059002a3c547b18e111d223b847f981cf0b2201a401384b90512054c0f680c9015d016605080d300b2183203ac021040602240cd84d502ae01ea010c40900330064010807480f73fe474b818d1fc5019e06f81b5185e382470286731c15008600c844d033213dc2798515015a146c3ad946c80330664279851509ee000404b83a901ee053a005c019020a002a00cc019030e022480140198032402a00dc08502b6080c8134001808a0002002c351106243c42c481e71d01000600080b10332008403d80670002028405880a5033605ac0cc8103000a13cc230801a800b02c4081800100f6025405080a5033605ac0cc8413000901ee033819b016202940b5819b035e00340768c5f00f63222042d009033e405a033c0a5000202840cd80b102d600340cc80e501da040c0338623035e2bec66480e30a5a034c0c88c89012a028479c8cdf01820016002801a80cf009c240816b035e02140c58afb191233240718cdf0a5a034c0639277175202e40f794488043034c0c84001833602c4052816b001a03b4022802100ce00040964067835e32240e98fe11d2212e46644021833602c4052816b035e0184022800d01da040c033815519120224082802118be01ee6648cdf168230c2010c015000215d406f83c71c2900660ad901e8017067c10190008003006400b83f10042002c2e180190c16003400a8001153649fc13a90c48003002c2e180190c1626540068021020601ec0fa8035082a000400e845f013606742c280a901324692054c16313aa030a04dc415000213ac29080998132014203dc25f218a089406f8c05123d008600585c30032182c01a8155132a005c15080a5013602ac000801d08be066c0cc8313055e1ba495986aa803300640cd94d68033165c017400b8032535c03d8019002e046401084f709e2066425686e9062602a4909800a815313c425691b50ab5008608c85c1024a181c058802108a101ee00c8017002a055407b80ad02da145c27882af110217945164021855e54b200cc01702ba066c0ca817f01ee2c7c0c84017825203dc253807b0336057c00b802101f2047c0b485710032076a00bc01700f704a42538015022e05cc2d080cb07d601ec8fd919724ae02a44d1407b894e032c204807a8197129c0b981170206041c00a8021030205ec03d80cb009e0b0c906846f0341005600a8045011f03b46444015823200541d080450c46420466f407b89e606640a24021806a04940104015802a05b40ac4015811e048402281590a36034484d8015033213ac08f80d508ed0056047812101a2426c28d8045002a040c0c8811f033601ec007809b02a10346256851b011e04840228015081251b48f9816103320344058819700e9058620490930bde147a0acc1590812457479b91f3033211442ce888082b305642b8808f0242011400a909b00f6066408f8593006a104c154407ba13603940228015020606740c881a70232191403d9395130a0c4a0acc08f0242011400a819b032a3cdc84d81928243041c2538117002e48da047c045002a166c0478107094e04a42b887470c8a48d431f91d5072605842b98371265d023e8028611012202b2030c103004d00560ac819b034a06bc0cc815503561a2c340816302fe0abc150844506260034047812118620054030408f8ada05540d7868b02c60abc0bf82a1088a023c1898061164e0056a20801501123e420d5c1a500ea06aa0d7c4a702e506ae0d2812c834f076408282da834b05640cc80490b3a3bd43d1925682b305640d2909b01ee04a20d2c15921261a2c340843d2a1e02b20acc11f0d16056402841978b26103a0c9c11f032300d40928846805700ac0c380891f4500ae7d7815b1f4900160158004831742d400241899c6e00120c0c2e5000905fe1aa8004826304c4002417b85ba00120bac2e3000905ce711800481030204002416f8f1e00120b6cf4b000905ae13b800482ab05540024169840200120b2c1e30009058e3628004807300e40024127824e00120acc75d0009055e3a58004829f343c002414d930600120a5c93d0009050e49d800482831bac0024025804a001209fc943000904ee4008004827341fc002412fa57e0012094c67b0009048e75d800482433834002411b9ce6001208cc8c90009045e9d58004822304a4002410b87f20012083c5310009040e0e3800481fb1e1c00240f78ef60012079c771000903be3c5800481db072400240e58386001206dc4950009034e2498004819f1ddc00240ad8a9a0012050c54b000902662a48004812b151c00240938a8a0012048c5330009022e09582031b4101fe6d481f31f7d01e687185de80eb0014204855480e71234002406f80ce009a026ceed0009007e067800480133bac26e8fee800f19d47ec4005800e094c0e2800501ee045a002c119008a001c12981c5000a001c0858252800b001c1298005009a05fc00f800903e203cc0888192801305fc003825301a600140bf801f000e094c055800922da) (q (ReplayFast.packedGroup 6 0x3b4081811d002e397c0508ffb0e3e0c640d182fb186100d6015819b02ea1474098810301da000403d402b820603b4000811d002e025c1a38199014224d200bc10301da01e401a803b002e00aa01dc03509aa47240cd802f0332397c06680f50b820494018872301d208f4001803b1da2056c8558ece806b13548e4844d006a066407a40358332112c03884d5239200fc7d184dd1d9d005e081848101da00bc22580eb0b2e010400b860f006a01ee08e8199019901e6000811c80571204015807580024722038c19b1d02040c0768089088a066c000811d0332397a036c02f047a047c22782e7013a029c0cd806b00da39fc7438247049a000c73a85d1212a167c14080c680db047c0cd8069023e02740cd806b089e029c173806d1f4e00fe01f84b901f501b611e819b005e0a3c123824d1ea23c442e8909504ae167c2678fab1f5212ec33b8cc680d73e947de828f1d0901a67c88f97051e39fa032c71f29ce4c4c3588b17040d001e7e380071f9d017e0798014809729dc0fd8c70806311342e080310c11005609280150ec500d62e180348077137409b82611f6d00be01d802f01de1c0c025859b00bd012e01780ef0076123c2fe8182805f00bc01d848f0232337a017c08f06fe00bc032853d007603dc09c812f00c233245fa91a725262ea43f6905b0fc2210ca4193ad029230c41c99211169a279c62f8101009501960728afa805f00bc076805b8206047201dc13b005f00ec02d802f00ca1afc87580d303524b1c50380fd031e236407f403b807600bc02d8ec5258e040c35f90eb140e1e6490d909b031201a41e3806b02960ee4a9a80fe80d735d40958e1e80d3426c90d8ec5022a052a017c0d300b600040174065a58e034c00b405b891e00049f2805b0be6123c2fe801701ca040c21e8ef50022003c040812f021d016e0008552809f12a4354816e80831afc083813e8027004c02780a101b9004e0208013009f02846ee4013821a004a020c013011204346e6401380d2004c6a2804f01b6118c235806b00860194209816500b6486c3cc90eb0042010470e8ea91cb240f4049811309761ca454b40659a8a010c762846b08d241ec39f80f1049e0164032405b9a8a010c762846b08c6059490d879921d638747548f431cb240f477d8137039e016c17d895480d7013c0509018809f01a402781f32019013e03480131a8a013c036816521d601aa036c0f100d501967a18e5920763e1c81e8ea900ca41a42f1404f88e201a4009804f00d707cc817404f82063b148db804f054a35e452681f3014501a60098d451b8237542cb83f107ea041c00790512182118c03f40139a8a04ac6e081051b9a004c6ed8043940e118c1614013820a37342ea8d4500263f548e68d871d8a3634231802120f61cfc12784c104ca3602009c6a1020a37342ea8d451d8a363402184b5020e1b0412780131b02016623184c080873b146c681051b9a1e646c084bb0026034c10480c6807b0594875403b820e053a018c55f007600d200ac5bf006900360458fa7021a369a000c00100320664081802d24ae010c03888d724320054006803109e612b428e80eb09ee066c26a805910fe50fc19d8319237209ec9f98313007a39bc0d88f3e807b01a474e902505ea00f2034c267049a3a7c17b8b2a80b33de473d8f03220a43cc11c40158032066c0c084d5033200640818001005a495c075803100b213dc224801502fe01a47be8ec900d616d43ad8f8880d70cdc39b40698b5e08e44378867221a2274136806b1d8e3b2c33b857f052101660cc81030002006401684f70e3621fa01ec4bb187100360cc8103000200640168071001a235c05a803109e6147492b80eb09ee0f7c0cd84d500b2059c7b28e931dc61ed443f813700d63c9c18c91a9039e00f43ec40598332040c0008019005a01c400688d7006213cc256851d09ee495c0cd80591ec23a3c3da887f287e0cec79291b904f64fcc1898feb09760bec61c40598332040c0008019005a003422480150062495c0cd84d50b5e01a443f8319135201f42be80591fea3b9c74a873700d622a202cc5af066601ac7708ee51cc219dc02c406989aa3b0c0358332801b00c400c819902060004016925701d6003443f8f61033e3d92018c0310b7a01b426a832f008700640cd8180806300640cd8181008600640cc8103000200b492b80eb03361354224801500623bc477985b1048e15fc03c82388063495c07584d500d20c7c0188e9d026e020a018c863006208e2021c1990206000400c802d24ae01241ef819b09aa3a3c76f81670b62010c22480151fca3fa42bf867700b226a47f540598976021c1204043a42641ac7928feb04860992016c04900ee10fc0594021812a1c5200cc0591f220164081801900ee000401080b3008600b400690af2a62066c0cc80e509aa01d403d8f011d6a37d40e88069026e0c7c0bc87d70fb61e5c40380b71c6a519423a82ad1e6a16dc110407b820603b40cd8199000206bc010800d003254c4857805900ea011404d84bb169a093411f8f711ee6170c8d940759cc639b40428e7880b3040c00c8077000200840598043001a42bca98819b040601d402c807b01423aac01080190206066c0009531001a42bc03b80b3008601d402c807b035e000400680a10206026204dcc9116a60d3463140998972) (ReplayFast.packedGroup 5 0x24c2008c0070022066c0b681748023001c240803a80133b740de84dd00123dec09e8f40800f001c007c051001e004481981f31bb1004609581051ba5003e09490ea800f001c76e800f00ae004c02e80210022010c762907b00b222bc00b812b1b22377c1328d82802f40fc7a382651d55004e685812b1add0046010873e801f001c02e81031dba004426f896522ea486484d921b0026281c00884df00ba1e6400740119bc204ac820400f801e04ac6ef8d911b0628a40d6400fa07e3d1c7108eab051206b2003c00707f603640818edd09ba259492b821d0a81001e06981031dba001c00780d900a601547508f41002e03b408e8185024a004401440179dba064427b83a900231c8c11e82652055003e003800f08c621cc23581030266005c10e8e55004e040c008811329f6385a00bcd0b007a370a003d1b7026900160728ae2800700140588002800b00d42408017020600bc00082cf0082061c0828fb1068e41ec0cc8997068a012a001c035020600bc0028003014e01ba002c02f018e040c0168017006a0664076810300020474066819b011a00fc33b8675000a137476c8ed70b8e167430b8023009e01f2002c75b1f69000e01a8481002e00140368002800b005c08180b300ee025a001c017033601a400b80350902113c205809d05ce00040cd8003000a133c00e8007215e0124031811900c9018e0678732803b00bc0634007800a00d4240801702ee001c8e090950b3e19b413540078332066c16f927d0b4a09ac3ad80d6800b00048bf85a306060c1c12b922900921aa4357836b1aa61c8401a8481002e00bc06388d1000d000e00b80350902113c2058001005e007400280031bf6031c08c8007251a035a001c00303360c4ca208b26800b018c00e80030332040c01a848103360c6416f8067128a02ec06f845f017a11ec14184f9054601aca20800480d7166c17540678336066403182df1dfe0c6400e8003002e379c8f081a30236040c01a8481033600bc08c8649246a048c152875b00ce092c04f4063803a000c00b80350902113c0cc819b215e470418c833500c6379c99e88d7028e05b48f081a30e422d32031c103128a4444062401d8006005c01a8481089e102c04e81990206066c0178049215e470418c8063075e0d0c0be836f05c2007468e933d01be0a0c15188e7000a4a34a20404983320d144cb8b2e806b005c0cd803b00d601cc01a403f9f62137476a403b806a040c0768449087e066400080f5023900d600b819b000200ac7de806b033e01241fa8faf0abe0422015c0350056066c02481750a3a04c41f984a9097e0fd476280010332066c189855f0006))) (q (ReplayFast.packedGroup 4 0xc00283a1175230c492a88450fc2003400880bf19be05345fa4003819e00240058007001e004c00184568027002c0938006801f001c056800f0bee0874085400f8252087495887328017002400e81990026002c06b8127001d002e094930b0015004e0048199001e049c22b40118206011a006c103078d002e8d78060801302840398007033202840398007008a046c0048755001646dc06c400b8056007a002c0ed000a046400280730016000601780f30072011400a8001004a0032005c10312ca0394571853d0206259403984810206009c002802f029a2f7c07383a7125208340888891188e017c00280e515c6002c64094a505fd002e00280f305de3222002cc89000a040c0138c8b0a5e0e2c08d8c47008a259490287ed118a1d0435b83a50a7a05c49d18149005e031c8cc8b8d019e1ccc3968033024e079438286091a8e284c60b4009819e345c90b80078012002c0088007003611a400c83470ec5002600380750016034c0818011000e00644b280130062096c008800b0206001c00c89650026034c0928723036600c412e823d0011004e00882a709b60612005c1030022001c76e8013001601dc0178019033605b40b98965068e45cc39881bd09be0bf467540138022001c00980192391004e0818011000e00bc00c896500de) (q (ReplayFast.packedGroup 2 0x241dd930f1086211482d920500b6000466f814101c23322000c09101e60134000400780062bec00280070632000c00e83bb0016337c01b94b900b5002e00383950285001e18c8003000a0074003800918620de496588450fc24eb4664800b0222337a005c3bb006e050402d400980062bea003c00315f6) (ReplayFast.packedGroup 0 0x1ca000c0038c5f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34834 : (runProg 6 (evenMask 217) (s34834,get4 s34834 0) p34834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h60 h64 h76 h80 h88 h92 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,Z7733,(R u1 Z3 1)⟩,⟨Z930,Z4651,Z930,Z930⟩,⟨(R Z1787 u39 39),Z5573,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2673,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1091,(R (R Z4859 u38 38) u102 102),Z1091,Z1091⟩,⟨Z2030,(R (R Z5718 u38 38) u102 102),Z2030,Z2030⟩,⟨Z2867,(R (R Z7228 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z340,Z4206,Z340,Z340⟩,⟨Z1341,(R Z5295 u60 60),Z1341,Z1341⟩,⟨(R u44 Z2253 44),Z5990,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3028,Z7491,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z543 76),Z4470,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1505 29),(R (R Z5445 u38 38) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),Z6759,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3301,Z7609,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,Z7772,(R u65 Z28 65)⟩,⟨Z962,Z4694,Z962,Z962⟩,⟨(R u44 Z1823 44),Z5612,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2731 u125 125),(R Z7026 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z179,Z3810,Z179,Z179⟩,⟨(R Z1142 u88 88),Z4894,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2084 45),Z5745,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R Z7264 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4274,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1369,Z5335,Z1369,Z1369⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z6190 u92 92),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3079,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4518 u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z5474 u38 38) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2556 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3325,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R Z7842 u64 64),(R u1 Z45 1)⟩,⟨Z992,Z4795,Z992,Z992⟩,⟨Z1850,(R Z5644 u60 60),Z1850,Z1850⟩,⟨Z2782,Z7099,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,Z5223,Z1190,Z1190⟩,⟨Z2171,(R Z5783 u60 60),Z2171,Z2171⟩,⟨(R Z2968 u60 60),(R (R Z7320 u24 24) u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4349,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1408 u92 92),(R Z5379 u60 60),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u44 Z2446 44),(R (R Z6462 u24 24) u88 88),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R Z3181 u64 64),(R Z7538 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4553 u38 38) u102 102),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5501,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),Z6843,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3382,(R (R Z7663 u24 24) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4824,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1917 109),Z5689,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2823 103),(R Z7177 u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4011,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1293 93),(R Z5255 u60 60),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2205,Z5839,Z2205,Z2205⟩,⟨Z2989,(R Z7345 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z501 76),Z4404,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1484 93),Z5419,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),(R Z6566 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u127 Z3255 127),(R Z7579 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z894,(R (R Z4601 u38 38) u102 102),Z894,Z894⟩,⟨(R Z1734 u38 38),Z5537,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2653 u60 60),(R Z6883 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3452,(R Z7689 u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3506,(R Z7740 u64 64),(R u1 Z11 1)⟩,⟨Z934,Z4660,Z934,Z934⟩,⟨(R u103 Z1796 103),(R Z5578 u60 60),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2677,(R (R Z6977 u24 24) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z148,Z3762,Z148,Z148⟩,⟨Z1114,(R (R Z4869 u38 38) u102 102),Z1114,Z1114⟩,⟨Z2050,(R (R (R Z5722 u38 38) u60 60) u102 102),Z2050,Z2050⟩,⟨Z2874,(R (R Z7233 u24 24) u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4219 u38 38) u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1352,Z5303,Z1352,Z1352⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z6015,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨(R u127 Z3032 127),Z7498,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R u76 Z547 76),Z4486,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1509 29),Z5452,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2528 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3305,Z7619,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z7790 u64 64),(R u65 Z32 65)⟩,⟨Z970,Z4702,Z970,Z970⟩,⟨(R u44 Z1829 44),(R (R Z5618 u38 38) u102 102),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2745,Z7055,Z2745,Z2745⟩⟩,⟨⟨Z183,Z3823,Z183,Z183⟩,⟨Z1146,Z4899,Z1146,Z1146⟩,⟨(R u109 Z2115 109),(R (R Z5755 u38 38) u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),Z7278,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z386,Z4292,Z386,Z386⟩,⟨Z1381,Z5347,Z1381,Z1381⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6399 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3099 u108 108),(R Z7517 u92 92),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4527,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1580 93),(R (R (R Z5478 u38 38) u60 60) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,(R (R Z6824 u24 24) u88 88),Z2575,Z2575⟩,⟨Z3335,(R (R Z7647 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,Z4800,Z999,Z999⟩,⟨Z1857,Z5658,Z1857,Z1857⟩,⟨(R Z2786 u102 102),(R (R Z7109 u24 24) u88 88),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u14 Z249 14),Z3876,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1196 u88 88),Z5230,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2183 u108 108),(R (R (R Z5799 u38 38) u60 60) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2973,Z7326,Z2973,Z2973⟩⟩,⟨⟨Z459,(R Z4357 u60 60),Z459,Z459⟩,⟨Z1414,(R (R Z5385 u38 38) u102 102),Z1414,Z1414⟩,⟨(R u80 Z2477 80),(R (R Z6482 u24 24) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3197,(R Z7560 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4564,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1642 80),Z5509,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2613 113),(R Z6855 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3395,(R (R Z7673 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3668,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4834,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u103 Z2009 103),Z5696,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z7203 u24 24) u88 88),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z314,(R (R Z4016 u38 38) u102 102),Z314,Z314⟩,⟨Z1309,(R Z5265 u60 60),Z1309,Z1309⟩,⟨Z2229,Z5845,Z2229,Z2229⟩,⟨Z2993,(R Z7351 u92 92),Z2993,Z2993⟩⟩,⟨⟨Z524,Z4422,Z524,Z524⟩,⟨(R u93 Z1489 93),Z5426,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R Z6598 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7585 u92 92),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z906,(R (R Z4605 u38 38) u102 102),Z906,Z906⟩,⟨Z1752,Z5545,Z1752,Z1752⟩,⟨Z2661,Z6909,Z2661,Z2661⟩,⟨Z3458,(R Z7700 u92 92),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,Z7746,(R u65 Z20 65)⟩,⟨Z944,Z4667,Z944,Z944⟩,⟨Z1800,Z5588,Z1800,Z1800⟩,⟨Z2681,(R Z6984 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z164,Z3767,Z164,Z164⟩,⟨(R Z1119 u24 24),(R (R (R Z4873 u38 38) u60 60) u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2063 103),(R Z5735 u60 60),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2883,(R Z7240 u92 92),Z2883,Z2883⟩⟩,⟨⟨Z353,Z4232,Z353,Z353⟩,⟨(R Z1356 u92 92),(R Z5310 u60 60),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2304 45),(R (R Z6055 u24 24) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u127 Z3037 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z556,Z4493,Z556,Z556⟩,⟨(R u93 Z1530 93),Z5458,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2532 49),(R Z6805 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3316,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3582,Z7805,(R u1 Z37 1)⟩,⟨Z981,Z4771,Z981,Z981⟩,⟨Z1834,(R (R (R Z5622 u38 38) u60 60) u102 102),Z1834,Z1834⟩,⟨Z2762,(R (R Z7083 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u76 Z187 76),Z3843,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1167,Z5203,Z1167,Z1167⟩,⟨(R u109 Z2128 109),(R (R Z5759 u38 38) u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z397 80),Z4298,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1385,Z5358,Z1385,Z1385⟩,⟨(R u109 Z2356 109),Z6410,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3103 u92 92) u108 108),Z7522,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4534,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),(R Z5491 u60 60),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2579 49),(R Z6830 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3347,(R (R Z7654 u24 24) u88 88),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,Z4808,Z1009,Z1009⟩,⟨(R Z1866 u108 108),Z5668,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2815 127),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u14 Z264 14),Z3881,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1200,(R (R Z5238 u38 38) u102 102),Z1200,Z1200⟩,⟨Z2187,(R (R (R Z5804 u38 38) u60 60) u102 102),Z2187,Z2187⟩,⟨Z2979,(R (R Z7334 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z477 14),Z4373,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5399,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u49 Z2492 49),(R Z6494 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3205 u125 125),(R (R Z7568 u24 24) u88 88),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4584,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5519,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),Z6861,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3413,(R (R Z7678 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1057 29),(R (R Z4840 u38 38) u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2016 103),(R Z5702 u60 60),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2841,Z7209,Z2841,Z2841⟩⟩,⟨⟨(R Z323 u39 39),Z4030,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1316,Z5275,Z1316,Z1316⟩,⟨(R (R Z2236 u108 108) u111 111),Z5853,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z2997,Z7364,Z2997,Z2997⟩⟩,⟨⟨Z531,(R (R Z4435 u38 38) u102 102),Z531,Z531⟩,⟨(R u93 Z1494 93),Z5432,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2515 113),(R Z6711 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u127 Z3293 127),Z7591,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z921,(R (R (R Z4610 u38 38) u60 60) u102 102),Z921,Z921⟩,⟨(R Z1759 u102 102),(R (R Z5554 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2665,(R (R Z6947 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3464,(R Z7706 u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R Z7762 u64 64),(R u65 Z24 65)⟩,⟨Z957,(R Z4681 u60 60),Z957,Z957⟩,⟨Z1818,Z5603,Z1818,Z1818⟩,⟨(R u113 Z2713 113),Z7013,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3794,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1131,Z4887,Z1131,Z1131⟩,⟨Z2073,(R Z5740 u60 60),Z2073,Z2073⟩,⟨(R Z2890 u88 88),Z7249,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z366,(R Z4244 u60 60),Z366,Z366⟩,⟨Z1360,Z5325,Z1360,Z1360⟩,⟨(R u109 Z2317 109),(R Z6126 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 Z3043 127),(R (R Z7507 u24 24) u88 88),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4502 u60 60),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1552 u78 78),(R (R Z5464 u38 38) u102 102),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2552 113),Z6813,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3320,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z7817 u64 64),(R u1 Z41 1)⟩,⟨Z986,(R Z4781 u60 60),Z986,Z986⟩,⟨(R u44 Z1838 44),(R Z5635 u60 60),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2773,Z7089,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1172 u24 24),(R (R Z5213 u38 38) u102 102),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2151 44),Z5775,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2953,Z7314,Z2953,Z2953⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4333 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,(R Z5370 u60 60),Z1403,Z1403⟩,⟨(R u45 Z2383 45),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3158,(R Z7530 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z750 u13 13),(R Z4542 u60 60),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5496 u60 60),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2589 49),(R (R Z6838 u64 64) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3355,(R (R Z7658 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨Z1019,Z4814,Z1019,Z1019⟩,⟨Z1871,(R (R Z5674 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u103 Z2819 103),Z7158,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z294 u78 78),Z3996,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1281 93),Z5245,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2196 44),(R (R Z5809 u38 38) u102 102),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2985,(R (R Z7339 u24 24) u88 88),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4388 u38 38) u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1473 29),(R Z5409 u60 60),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2499 49),Z6534,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3209 u125 125),(R (R Z7573 u24 24) u88 88),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4596 u38 38) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5527,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2649 u60 60),(R Z6873 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3427,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z4847,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 Z2025 103) u111 111),Z5710,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7217,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z332,Z4044,Z332,Z332⟩,⟨Z1323,(R (R Z5281 u38 38) u102 102),Z1323,Z1323⟩,⟨(R Z2241 u111 111),Z5864,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3019,(R Z7376 u64 64),Z3019,Z3019⟩⟩,⟨⟨(R Z536 u12 12),Z4450,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),Z5437,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u127 Z3297 127),Z7599,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z926,(R (R Z4614 u38 38) u102 102),Z926,Z926⟩,⟨(R Z1763 u102 102),Z5567,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2669,Z6957,Z2669,Z2669⟩,⟨Z3489,(R (R Z7722 u64 64) u92 92),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7735,(R u1 Z5 1)⟩,⟨Z931,Z4652,Z931,Z931⟩,⟨(R Z1788 u39 39),(R Z5574 u60 60),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2674,(R (R Z6972 u24 24) u88 88),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z4862,Z1095,Z1095⟩,⟨Z2047,(R (R Z5719 u38 38) u102 102),Z2047,Z2047⟩,⟨Z2868,(R (R Z7229 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u103 Z341 103),Z4210,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1342,Z5296,Z1342,Z1342⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5994,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3029,Z7492,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z544 76),Z4474,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5447,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2525 49),(R Z6763 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3302,Z7610,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,(R Z7775 u64 64),(R u65 Z29 65)⟩,⟨Z967,Z4696,Z967,Z967⟩,⟨(R u44 Z1826 44),Z5613,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2734,Z7039,Z2734,Z2734⟩⟩,⟨⟨Z180,Z3813,Z180,Z180⟩,⟨(R Z1143 u88 88),(R Z4895 u60 60),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2095 45),(R Z5747 u60 60),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u49 Z2902 49),Z7266,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z380,(R (R Z4278 u38 38) u102 102),Z380,Z380⟩,⟨Z1370,(R Z5337 u60 60),Z1370,Z1370⟩,⟨Z2329,(R (R Z6246 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3080,(R Z7512 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4519 u38 38) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z5475 u38 38) u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3326,(R (R Z7643 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R Z7847 u64 64),(R u65 Z62 65)⟩,⟨Z993,(R Z4796 u60 60),Z993,Z993⟩,⟨Z1851,Z5645,Z1851,Z1851⟩,⟨(R Z2783 u102 102),(R Z7106 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1191,(R (R Z5226 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2179,(R Z5786 u60 60),Z2179,Z2179⟩,⟨(R Z2969 u60 60),(R Z7321 u92 92),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4350,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1409 u92 92),Z5380,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6470 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),Z7552,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4555 u38 38) u102 102),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5503 u60 60),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2604 113),(R Z6847 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3384,(R (R Z7664 u24 24) u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1038 u88 88),Z4826,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2004 103),(R Z5690 u60 60),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7178,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4013 u38 38) u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u93 Z1299 93),(R (R Z5259 u38 38) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2208,Z5841,Z2208,Z2208⟩,⟨Z2990,(R Z7347 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z505,Z4413,Z505,Z505⟩,⟨(R u93 Z1485 93),(R (R Z5422 u38 38) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),(R Z6567 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7580 u92 92),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z895,(R (R Z4602 u38 38) u102 102),Z895,Z895⟩,⟨(R Z1735 u38 38),(R Z5539 u60 60),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2654 u60 60),(R (R Z6889 u24 24) u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3454,(R (R Z7696 u64 64) u92 92),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,Z7742,(R u1 Z16 1)⟩,⟨Z936,(R Z4662 u60 60),Z936,Z936⟩,⟨(R u103 Z1797 103),Z5579,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2678,(R (R Z6978 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z160,Z3763,Z160,Z160⟩,⟨(R Z1116 u24 24),(R (R Z4870 u38 38) u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z5723 u38 38) u102 102),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2877,(R (R Z7235 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u103 Z345 103),Z4226,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1353,(R Z5304 u60 60),Z1353,Z1353⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),(R Z6026 u64 64),(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨Z3033,Z7499,Z3033,Z3033⟩⟩,⟨⟨(R u76 Z548 76),Z4488,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5454,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2529 49),Z6796,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3307,(R Z7622 u64 64),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R Z7795 u64 64),(R u65 Z34 65)⟩,⟨Z971,Z4704,Z971,Z971⟩,⟨Z1830,(R (R Z5619 u38 38) u102 102),Z1830,Z1830⟩,⟨Z2749,(R (R Z7056 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u76 Z184 76),Z3829,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1147 u88 88),(R Z4901 u60 60),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5756 u38 38) u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R Z7282 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z390 80),Z4294,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1382,(R Z5349 u60 60),Z1382,Z1382⟩,⟨(R u45 Z2335 45),(R (R Z6402 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3100 u92 92),(R Z7519 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z724,Z4528,Z724,Z724⟩,⟨(R u93 Z1581 93),(R (R Z5479 u38 38) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),(R (R Z6826 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3337,(R (R Z7649 u24 24) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,Z4802,Z1003,Z1003⟩,⟨Z1860,(R Z5660 u60 60),Z1860,Z1860⟩,⟨Z2787,(R (R Z7110 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z255 14),Z3877,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1197 u88 88),(R Z5232 u60 60),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2184 u108 108),(R (R Z5800 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2975,Z7327,Z2975,Z2975⟩⟩,⟨⟨(R u14 Z465 14),(R Z4358 u60 60),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1415,(R (R Z5386 u38 38) u102 102),Z1415,Z1415⟩,⟨(R u80 Z2481 80),(R (R Z6486 u24 24) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3198,(R Z7563 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4568,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u80 Z1648 80),(R (R Z5512 u38 38) u102 102),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2614 113),Z6857,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3397,(R (R Z7674 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1042,(R Z4835 u60 60),Z1042,Z1042⟩,⟨(R u103 Z2010 103),Z5698,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u127 Z2831 127),(R Z7204 u92 92),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z317,Z4023,Z317,Z317⟩,⟨Z1310,Z5266,Z1310,Z1310⟩,⟨Z2230,(R Z5847 u60 60),Z2230,Z2230⟩,⟨Z2994,(R (R Z7352 u64 64) u92 92),Z2994,Z2994⟩⟩,⟨⟨Z525,Z4426,Z525,Z525⟩,⟨(R u93 Z1490 93),Z5427,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R Z6599 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7587 u64 64) u92 92),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z907,(R (R Z4607 u38 38) u102 102),Z907,Z907⟩,⟨Z1753,Z5546,Z1753,Z1753⟩,⟨Z2662,Z6918,Z2662,Z2662⟩,⟨Z3460,(R Z7702 u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R Z7747 u64 64),(R u65 Z21 65)⟩,⟨Z953,Z4668,Z953,Z953⟩,⟨(R u103 Z1808 103),Z5593,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2682 49),(R (R Z6991 u64 64) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3773,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1121 u24 24),(R (R Z4874 u38 38) u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2064 103),Z5736,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2887,(R Z7242 u92 92),Z2887,Z2887⟩⟩,⟨⟨Z354,Z4234,Z354,Z354⟩,⟨(R Z1357 u92 92),(R (R Z5318 u38 38) u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6058 u92 92),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u127 Z3038 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z564,Z4494,Z564,Z564⟩,⟨(R u93 Z1531 93),Z5459,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3317,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R Z7807 u64 64),(R u1 Z38 1)⟩,⟨Z983,Z4773,Z983,Z983⟩,⟨(R u44 Z1835 44),(R (R Z5623 u38 38) u102 102),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2764,(R Z7084 u92 92),Z2764,Z2764⟩⟩,⟨⟨Z190,Z3847,Z190,Z190⟩,⟨(R Z1169 u24 24),(R Z5205 u60 60),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2133,Z5768,Z2133,Z2133⟩,⟨(R u113 Z2939 113),(R Z7309 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4306,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1400,Z5359,Z1400,Z1400⟩,⟨(R u109 Z2358 109),Z6414,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3104 u92 92) u108 108),Z7525,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4536,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5492,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2586 49),(R Z6831 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3351,(R (R Z7655 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1011 u24 24),(R Z4810 u60 60),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1868 u108 108),(R Z5669 u60 60),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u103 Z2816 103),(R (R Z7127 u64 64) u92 92),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z270 u38 38),Z3915,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1254,Z5242,Z1254,Z1254⟩,⟨(R Z2188 u108 108),(R (R Z5805 u38 38) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2982,(R (R Z7335 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u14 Z478 14),Z4374,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5400 u60 60),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u49 Z2494 49),(R Z6498 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3206 u125 125),(R (R Z7569 u24 24) u88 88),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4593 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5522,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2626,(R Z6862 u64 64),Z2626,Z2626⟩,⟨Z3417,(R (R Z7679 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1065,Z4843,Z1065,Z1065⟩,⟨(R u103 Z2019 103),Z5703,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2843,Z7213,Z2843,Z2843⟩⟩,⟨⟨(R Z326 u39 39),(R Z4038 u60 60),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1317,(R (R Z5278 u38 38) u102 102),Z1317,Z1317⟩,⟨(R (R Z2237 u108 108) u111 111),Z5855,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z2998,Z7365,Z2998,Z2998⟩⟩,⟨⟨Z532,Z4442,Z532,Z532⟩,⟨(R u93 Z1496 93),Z5433,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u127 Z3294 127),Z7594,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z922,(R (R (R Z4611 u38 38) u60 60) u102 102),Z922,Z922⟩,⟨(R Z1760 u102 102),(R (R Z5555 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2666,(R Z6948 u92 92),Z2666,Z2666⟩,⟨Z3465,(R Z7707 u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,(R Z7767 u64 64),(R u65 Z25 65)⟩,⟨Z958,(R Z4684 u60 60),Z958,Z958⟩,⟨(R u44 Z1820 44),(R Z5605 u60 60),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2714 113),Z7014,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3797,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1138,Z4890,Z1138,Z1138⟩,⟨Z2074,Z5741,Z2074,Z2074⟩,⟨(R Z2891 u88 88),(R Z7256 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4246,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1362,Z5330,Z1362,Z1362⟩,⟨(R u109 Z2322 109),Z6182,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 Z3044 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4506,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1553,Z5469,Z1553,Z1553⟩,⟨(R u113 Z2553 113),Z6815,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3321,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,Z7833,(R u1 Z42 1)⟩,⟨Z988,Z4786,Z988,Z988⟩,⟨Z1845,Z5638,Z1845,Z1845⟩,⟨Z2775,Z7093,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z3857,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1173 u24 24),Z5215,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z2152 44),(R Z5776 u60 60),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2964,Z7315,Z2964,Z2964⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4334 u38 38) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1404,(R (R Z5373 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u45 Z2386 45),(R (R (R Z6451 u24 24) u88 88) u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3175,Z7533,Z3175,Z3175⟩⟩,⟨⟨(R u80 Z755 80),(R Z4543 u60 60),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1606,Z5497,Z1606,Z1606⟩,⟨(R u49 Z2590 49),Z6839,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3357,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,(R (R Z4817 u38 38) u102 102),Z1025,Z1025⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5675 u38 38) u102 102),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2820,(R Z7172 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3998,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u93 Z1286 93),(R (R Z5249 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2197 44),(R (R (R Z5811 u38 38) u60 60) u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2986,(R (R Z7341 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z495,Z4393,Z495,Z495⟩,⟨(R u29 Z1474 29),Z5410,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2502 49),Z6535,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u127 Z3242 127),(R (R Z7576 u24 24) u88 88),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4597 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5529 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2650 u60 60),Z6875,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3428,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R (R Z4850 u38 38) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2027 103) u111 111),Z5712,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z2863 u24 24),Z7218,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u103 Z333 103),Z4190,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1327,(R (R (R Z5282 u38 38) u60 60) u102 102),Z1327,Z1327⟩,⟨(R u44 Z2243 44),(R Z5866 u60 60),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3020 u60 60) u63 63),Z7383,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R u76 Z539 76),Z4452,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1502 29),Z5438,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),Z6750,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u127 Z3298 127),(R Z7604 u64 64),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z927,(R (R Z4615 u38 38) u102 102),Z927,Z927⟩,⟨Z1765,Z5568,Z1765,Z1765⟩,⟨Z2670,(R Z6958 u64 64),Z2670,Z2670⟩,⟨Z3493,(R (R Z7726 u64 64) u92 92),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3503,Z7738,(R u1 Z9 1)⟩,⟨Z932,Z4656,Z932,Z932⟩,⟨Z1789,Z5575,Z1789,Z1789⟩,⟨Z2675,(R (R Z6974 u24 24) u88 88),Z2675,Z2675⟩⟩,⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z1101,(R Z4865 u60 60),Z1101,Z1101⟩,⟨Z2048,(R (R Z5720 u38 38) u102 102),Z2048,Z2048⟩,⟨Z2871,(R (R Z7230 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u103 Z342 103),Z4214,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1350,Z5299,Z1350,Z1350⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),Z5998,(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨(R u127 Z3030 127),Z7495,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4478 u38 38) u102 102),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1507 29),Z5449,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2526 49),Z6771,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3303,(R Z7611 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3559,Z7784,(R u65 Z30 65)⟩,⟨Z968,(R Z4698 u60 60),Z968,Z968⟩,⟨(R u44 Z1827 44),(R Z5614 u60 60),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2736,(R (R Z7041 u24 24) u88 88),Z2736,Z2736⟩⟩,⟨⟨(R u76 Z181 76),Z3814,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1144 u88 88),Z4896,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2096 45),(R Z5750 u60 60),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u49 Z2913 49),Z7269,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u80 Z381 80),Z4286,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1374,Z5342,Z1374,Z1374⟩,⟨(R u45 Z2330 45),(R Z6250 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3083,(R Z7513 u92 92),Z3083,Z3083⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4520 u38 38) u102 102),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5476 u38 38) u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2558 113),(R (R Z6821 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3327,(R (R Z7644 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R Z7851 u64 64),(R u65 Z63 65)⟩,⟨Z997,Z4797,Z997,Z997⟩,⟨Z1854,(R Z5647 u60 60),Z1854,Z1854⟩,⟨(R Z2784 u102 102),(R (R (R Z7107 u24 24) u88 88) u92 92),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨Z1193,Z5228,Z1193,Z1193⟩,⟨Z2180,(R (R Z5797 u38 38) u102 102),Z2180,Z2180⟩,⟨(R Z2970 u60 60),Z7323,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4351,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1410 u92 92),(R (R Z5383 u38 38) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2475,(R (R Z6474 u24 24) u88 88),Z2475,Z2475⟩,⟨Z3183,Z7555,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4556 u38 38) u102 102),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5504,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2605 113),Z6848,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3385,(R (R Z7665 u24 24) u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1039 u92 92),Z4827,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 Z2006 103),Z5693,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u127 Z2828 127),Z7180,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z300,(R (R Z4014 u38 38) u102 102),Z300,Z300⟩,⟨Z1304,Z5263,Z1304,Z1304⟩,⟨Z2209,Z5843,Z2209,Z2209⟩,⟨Z2991,(R Z7348 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R Z510 u78 78),Z4414,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1486 93),Z5424,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),Z6570,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7582 u92 92),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z897,(R (R Z4603 u38 38) u102 102),Z897,Z897⟩,⟨Z1736,Z5540,Z1736,Z1736⟩,⟨Z2659,Z6903,Z2659,Z2659⟩,⟨Z3455,(R Z7697 u92 92),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z7743,(R u1 Z18 1)⟩,⟨Z941,(R Z4663 u60 60),Z941,Z941⟩,⟨(R u103 Z1798 103),(R Z5581 u60 60),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2679,(R (R Z6979 u24 24) u88 88),Z2679,Z2679⟩⟩,⟨⟨(R Z162 u12 12),Z3764,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1117 u24 24),(R (R Z4871 u38 38) u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2061 103),Z5733,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2878,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u103 Z346 103),Z4228,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1354 u92 92),Z5305,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2297 45),Z6046,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3034,(R Z7500 u64 64),Z3034,Z3034⟩⟩,⟨⟨Z551,Z4490,Z551,Z551⟩,⟨(R u93 Z1527 93),(R (R Z5455 u38 38) u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),Z6801,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3308,(R Z7626 u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z7796 u64 64),Z35⟩,⟨Z979,(R Z4722 u60 60),Z979,Z979⟩,⟨(R u44 Z1832 44),(R (R Z5620 u38 38) u102 102),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2757 u38 38),(R Z7067 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u76 Z185 76),Z3830,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1148,Z5198,Z1148,Z1148⟩,⟨(R u109 Z2121 109),(R (R Z5757 u38 38) u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R Z7291 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z392,Z4295,Z392,Z392⟩,⟨Z1383,Z5353,Z1383,Z1383⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6403 u24 24) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7520 u92 92),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z741,Z4530,Z741,Z741⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5489,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2577 49),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3339,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,(R (R Z4804 u38 38) u102 102),Z1004,Z1004⟩,⟨Z1863,(R (R Z5663 u38 38) u102 102),Z1863,Z1863⟩,⟨Z2794,(R (R Z7112 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u14 Z258 14),Z3878,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1198 u88 88),Z5235,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2185 u108 108),(R (R Z5802 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2976,(R (R (R Z7332 u24 24) u88 88) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u14 Z466 14),Z4361,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1418,(R (R (R Z5387 u38 38) u60 60) u102 102),Z1418,Z1418⟩,⟨(R (R Z2482 u108 108) u111 111),(R (R Z6487 u24 24) u88 88),(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,⟨Z3199,(R Z7565 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z830,(R Z4577 u60 60),Z830,Z830⟩,⟨(R (R Z1654 u88 88) u92 92),Z5516,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2615 113),Z6858,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3399,(R (R Z7675 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z4836,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2013 103),(R Z5699 u60 60),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7205,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z321,Z4024,Z321,Z321⟩,⟨Z1311,(R (R Z5268 u38 38) u102 102),Z1311,Z1311⟩,⟨Z2231,Z5848,Z2231,Z2231⟩,⟨Z2995,(R Z7361 u64 64),Z2995,Z2995⟩⟩,⟨⟨Z529,Z4430,Z529,Z529⟩,⟨(R u93 Z1491 93),(R Z5428 u60 60),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),Z6606,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u127 Z3291 127),Z7588,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z908,(R (R Z4608 u38 38) u102 102),Z908,Z908⟩,⟨Z1754,(R (R Z5552 u38 38) u102 102),Z1754,Z1754⟩,⟨Z2663,(R (R Z6920 u24 24) u88 88),Z2663,Z2663⟩,⟨Z3462,(R Z7703 u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,Z7756,(R u65 Z22 65)⟩,⟨Z954,Z4676,Z954,Z954⟩,⟨(R u103 Z1809 103),Z5596,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2688 49),Z6995,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3774,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1127,Z4885,Z1127,Z1127⟩,⟨(R u103 Z2065 103),Z5738,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2888 u88 88),(R Z7245 u92 92),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z357,Z4236,Z357,Z357⟩,⟨Z1358,Z5322,Z1358,Z1358⟩,⟨(R u109 Z2314 109),Z6118,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,(R (R Z7504 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4496,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1533 93),(R Z5461 u60 60),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2550 113),Z6808,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3318,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3587,(R Z7811 u64 64),(R u1 Z39 1)⟩,⟨Z984,Z4774,Z984,Z984⟩,⟨(R u44 Z1836 44),Z5633,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2769,Z7085,Z2769,Z2769⟩⟩,⟨⟨Z194,Z3848,Z194,Z194⟩,⟨(R Z1170 u24 24),Z5211,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2136,Z5770,Z2136,Z2136⟩,⟨(R Z2942 u125 125),Z7310,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z406,Z4322,Z406,Z406⟩,⟨Z1401,(R (R Z5364 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u109 Z2361 109),Z6418,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7527,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4538,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5494,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),(R Z6834 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3352,(R (R Z7656 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1015 u24 24),Z4811,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1869 u108 108),Z5670,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2817,(R Z7136 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z276,Z3986,Z276,Z276⟩,⟨(R u29 Z1255 29),Z5243,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,(R (R Z5807 u38 38) u102 102),Z2189,Z2189⟩,⟨Z2983,(R (R Z7337 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R Z483 u12 12),Z4382,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1468 29),Z5404,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2496 49),(R Z6502 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3207 u125 125),(R (R Z7570 u24 24) u88 88),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4594 u38 38) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5523 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,Z6869,Z2628,Z2628⟩,⟨Z3422,(R (R Z7680 u24 24) u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3730,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),Z4845,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2022 103),(R Z5705 u60 60),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2846,(R (R Z7215 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z329,(R Z4039 u60 60),Z329,Z329⟩,⟨Z1321,(R (R Z5279 u38 38) u102 102),Z1321,Z1321⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5857 u60 60),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z2999,Z7366,Z2999,Z2999⟩⟩,⟨⟨(R Z533 u12 12),Z4448,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5434 u38 38) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2517 113),Z6728,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u127 Z3295 127),(R Z7596 u64 64),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z923,(R (R (R Z4612 u38 38) u60 60) u102 102),Z923,Z923⟩,⟨(R Z1761 u102 102),(R (R (R Z5556 u38 38) u60 60) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2667,Z6949,Z2667,Z2667⟩,⟨Z3467,(R Z7709 u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R Z7768 u64 64),(R u65 Z26 65)⟩,⟨Z959,Z4687,Z959,Z959⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨(R u113 Z2719 113),Z7022,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3799,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1139,(R Z4891 u60 60),Z1139,Z1139⟩,⟨Z2076,Z5743,Z2076,Z2076⟩,⟨(R Z2892 u88 88),Z7259,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4254,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1363,(R (R Z5331 u38 38) u102 102),Z1363,Z1363⟩,⟨(R u109 Z2324 109),(R (R Z6186 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3045,(R (R Z7509 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4507,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1554 29),(R Z5470 u60 60),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),(R Z6817 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3323,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,Z7834,(R u1 Z43 1)⟩,⟨Z989,Z4787,Z989,Z989⟩,⟨Z1847,Z5641,Z1847,Z1847⟩,⟨Z2778,(R Z7094 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1186,Z5217,Z1186,Z1186⟩,⟨Z2156,Z5777,Z2156,Z2156⟩,⟨Z2965,Z7318,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4335 u38 38) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1406,Z5376,Z1406,Z1406⟩,⟨(R u45 Z2395 45),(R (R Z6454 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3176,Z7534,Z3176,Z3176⟩⟩,⟨⟨(R Z776 u111 111),Z4546,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5499,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2591 49),Z6840,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3359,(R (R Z7661 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1031,Z4819,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5676 u38 38) u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u127 (R u103 Z2821 103) 127),Z7174,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R Z296 u102 102),Z4002,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1287 93),Z5252,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2198 44),(R (R Z5812 u38 38) u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2987,(R (R (R Z7342 u24 24) u64 64) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z499 76),Z4402,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1477 29),(R Z5415 u60 60),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),Z6538,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u127 Z3244 127),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4599 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5530,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2651,(R Z6877 u64 64),Z2651,Z2651⟩,⟨Z3430,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),Z4852,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2028 103) u111 111),Z5713,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7219,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z335 103),Z4194,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1328,(R (R Z5283 u38 38) u102 102),Z1328,Z1328⟩,⟨(R u44 Z2244 44),(R Z5869 u60 60),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3023 u60 60),(R (R Z7489 u24 24) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4458 u60 60),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5440 u60 60),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2522,Z6751,Z2522,Z2522⟩,⟨(R u127 Z3299 127),Z7606,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z928,(R (R Z4616 u38 38) u102 102),Z928,Z928⟩,⟨Z1785,(R Z5569 u60 60),Z1785,Z1785⟩,⟨Z2671,(R (R Z6959 u24 24) u88 88),Z2671,Z2671⟩,⟨Z3495,(R (R Z7729 u64 64) u92 92),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3505,Z7739,(R u1 Z10 1)⟩,⟨Z933,Z4659,Z933,Z933⟩,⟨(R Z1791 u39 39),Z5577,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2676,(R (R Z6976 u24 24) u88 88),Z2676,Z2676⟩⟩,⟨⟨Z147,Z3761,Z147,Z147⟩,⟨Z1105,Z4866,Z1105,Z1105⟩,⟨Z2049,(R (R Z5721 u38 38) u102 102),Z2049,Z2049⟩,⟨Z2872,(R (R Z7232 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨Z343,(R (R Z4218 u38 38) u102 102),Z343,Z343⟩,⟨Z1351,(R Z5300 u60 60),Z1351,Z1351⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z6006,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R u127 Z3031 127),Z7496,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4479 u38 38) u102 102),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5451 u60 60),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2527 49),Z6774,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3304,Z7618,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R Z7786 u64 64),(R u65 Z31 65)⟩,⟨Z969,(R Z4700 u60 60),Z969,Z969⟩,⟨Z1828,Z5615,Z1828,Z1828⟩,⟨Z2743,Z7054,Z2743,Z2743⟩⟩,⟨⟨(R u76 Z182 76),Z3818,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1145 u88 88),(R Z4898 u60 60),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z5754 u38 38) u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2916,(R Z7271 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u80 Z384 80),Z4288,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1380,(R (R Z5343 u38 38) u102 102),Z1380,Z1380⟩,⟨(R u45 Z2332 45),(R (R Z6354 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3089,(R Z7516 u92 92),Z3089,Z3089⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4526,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5477 u38 38) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2574,(R (R Z6823 u24 24) u88 88),Z2574,Z2574⟩,⟨Z3328,(R (R Z7646 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z998,Z4799,Z998,Z998⟩,⟨Z1856,(R (R Z5654 u38 38) u102 102),Z1856,Z1856⟩,⟨(R Z2785 u102 102),(R (R Z7108 u24 24) u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R Z1195 u88 88),Z5229,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2182,(R (R Z5798 u38 38) u102 102),Z2182,Z2182⟩,⟨(R Z2972 u60 60),Z7324,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z455,Z4352,Z455,Z455⟩,⟨(R Z1411 u92 92),(R (R Z5384 u38 38) u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u80 Z2476 80),(R (R Z6478 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3195,(R Z7556 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4561,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5506 u60 60),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2612 113),Z6850,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3393,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4829 u38 38) u102 102),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u103 Z2007 103),Z5694,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2829 103),Z7202,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z308,(R (R Z4015 u38 38) u102 102),Z308,Z308⟩,⟨Z1307,Z5264,Z1307,Z1307⟩,⟨Z2215,(R Z5844 u60 60),Z2215,Z2215⟩,⟨Z2992,(R Z7350 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z512,Z4416,Z512,Z512⟩,⟨(R u93 Z1487 93),Z5425,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),Z6578,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7583 u92 92),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z904,(R (R Z4604 u38 38) u102 102),Z904,Z904⟩,⟨(R Z1737 u38 38),(R (R Z5542 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2660,Z6907,Z2660,Z2660⟩,⟨Z3456,(R Z7699 u92 92),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,Z7745,(R u65 Z19 65)⟩,⟨Z943,(R Z4664 u60 60),Z943,Z943⟩,⟨Z1799,(R Z5584 u60 60),Z1799,Z1799⟩,⟨Z2680,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R Z163 u12 12),Z3765,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1118 u24 24),(R (R Z4872 u38 38) u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2062 103),Z5734,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2880,(R Z7239 u92 92),Z2880,Z2880⟩⟩,⟨⟨Z347,Z4230,Z347,Z347⟩,⟨(R Z1355 u92 92),(R Z5307 u60 60),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2300 45),(R (R Z6054 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3035,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3035,Z3035⟩⟩,⟨⟨Z554,Z4492,Z554,Z554⟩,⟨(R u93 Z1528 93),Z5457,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),Z6803,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3310,(R Z7631 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3581,Z7803,(R u1 Z36 1)⟩,⟨Z980,(R Z4724 u60 60),Z980,Z980⟩,⟨(R u44 Z1833 44),(R (R Z5621 u38 38) u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2759 u38 38),Z7082,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z186,Z3840,Z186,Z186⟩,⟨Z1160,(R (R Z5199 u38 38) u102 102),Z1160,Z1160⟩,⟨(R u109 Z2122 109),(R (R (R Z5758 u38 38) u60 60) u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z7307,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z394 80),Z4296,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1384,(R (R Z5354 u38 38) u102 102),Z1384,Z1384⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6406 u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7521 u64 64) u92 92),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z742,Z4532,Z742,Z742⟩,⟨(R u93 Z1590 93),Z5490,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),(R Z6829 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3341,(R (R Z7652 u24 24) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,Z4806,Z1005,Z1005⟩,⟨(R Z1865 u108 108),Z5666,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2810 u39 39),(R (R Z7114 u24 24) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u14 Z261 14),Z3879,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1199 u88 88),Z5236,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2186 u108 108),(R (R Z5803 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2978,(R (R Z7333 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z476 14),Z4362,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1424,(R (R Z5388 u38 38) u102 102),Z1424,Z1424⟩,⟨(R u49 Z2490 49),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3201,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4579 u60 60),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5517,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),Z6860,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3412,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z113,Z3725,Z113,Z113⟩,⟨(R u29 Z1056 29),Z4839,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2015 103),Z5700,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2840,Z7206,Z2840,Z2840⟩⟩,⟨⟨(R Z322 u39 39),Z4028,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1315,Z5273,Z1315,Z1315⟩,⟨Z2235,(R Z5850 u60 60),Z2235,Z2235⟩,⟨Z2996,Z7362,Z2996,Z2996⟩⟩,⟨⟨Z530,(R (R Z4434 u38 38) u102 102),Z530,Z530⟩,⟨(R u93 Z1493 93),Z5429,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),(R Z6670 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u127 Z3292 127),Z7589,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z920,(R (R (R Z4609 u38 38) u60 60) u102 102),Z920,Z920⟩,⟨Z1758,(R (R Z5553 u38 38) u102 102),Z1758,Z1758⟩,⟨Z2664,Z6946,Z2664,Z2664⟩,⟨Z3463,(R (R Z7704 u64 64) u92 92),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7758 u64 64),(R u65 Z23 65)⟩,⟨Z955,Z4680,Z955,Z955⟩,⟨Z1815,(R (R Z5599 u38 38) u102 102),Z1815,Z1815⟩,⟨(R u113 Z2708 113),(R Z7000 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3793,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1128,(R Z4886 u60 60),Z1128,Z1128⟩,⟨(R u103 Z2066 103),Z5739,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2889 u88 88),(R (R Z7247 u64 64) u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z360,(R Z4242 u60 60),Z360,Z360⟩,⟨(R Z1359 u92 92),(R Z5324 u60 60),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z6122 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 Z3042 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4498,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1535 93),Z5462,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2551 113),Z6810,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3319,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7816 u64 64),(R u1 Z40 1)⟩,⟨Z985,(R (R Z4775 u38 38) u102 102),Z985,Z985⟩,⟨Z1837,Z5634,Z1837,Z1837⟩,⟨Z2771,Z7086,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z195 1),Z3852,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1171 u24 24),Z5212,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z2150 44),Z5772,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2946,Z7311,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,Z5368,Z1402,Z1402⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6447 u64 64),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7529,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4541 u60 60),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5495,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2588 49),(R Z6836 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3353,(R (R Z7657 u24 24) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,⟨Z1018,Z4813,Z1018,Z1018⟩,⟨(R Z1870 u108 108),(R (R Z5673 u38 38) u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u127 Z2818 127),Z7150,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z285,Z3990,Z285,Z285⟩,⟨Z1278,(R Z5244 u60 60),Z1278,Z1278⟩,⟨(R u44 Z2193 44),(R (R (R Z5808 u38 38) u60 60) u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2984,(R (R Z7338 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4387 u38 38) u102 102),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1470 29),Z5408,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2497 49),(R (R Z6531 u64 64) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3208 u125 125),(R (R Z7572 u24 24) u88 88),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4595 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5526,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z6871,Z2647,Z2647⟩,⟨Z3424,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3732,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),(R Z4846 u60 60),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z5708 u38 38) u102 102),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2852,(R Z7216 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u103 Z330 103),Z4042,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1322,(R (R Z5280 u38 38) u102 102),Z1322,Z1322⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5863 u60 60),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3015,(R Z7369 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R Z534 u12 12),Z4449,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1500,Z5436,Z1500,Z1500⟩,⟨(R u113 Z2518 113),(R Z6730 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u127 Z3296 127),Z7597,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z924,(R (R Z4613 u38 38) u102 102),Z924,Z924⟩,⟨Z1762,(R (R Z5557 u38 38) u102 102),Z1762,Z1762⟩,⟨Z2668,Z6953,Z2668,Z2668⟩,⟨Z3488,(R (R Z7711 u64 64) u92 92),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3538,Z7770,(R u65 Z27 65)⟩,⟨Z960,Z4688,Z960,Z960⟩,⟨Z1822,(R (R Z5608 u38 38) u102 102),Z1822,Z1822⟩,⟨(R u113 Z2720 113),Z7024,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3800,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1140,Z4892,Z1140,Z1140⟩,⟨(R Z2082 u102 102),(R Z5744 u60 60),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2893,Z7262,Z2893,Z2893⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4258,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1368,Z5333,Z1368,Z1368⟩,⟨(R u109 Z2326 109),(R (R Z6187 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3049,(R (R Z7510 u24 24) u88 88),Z3049,Z3049⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4517 u38 38) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z5471,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3324,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R Z7841 u64 64),(R u1 Z44 1)⟩,⟨Z991,(R (R Z4790 u38 38) u102 102),Z991,Z991⟩,⟨Z1848,Z5643,Z1848,Z1848⟩,⟨(R Z2781 u102 102),(R (R Z7095 u24 24) u88 88),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1187,(R Z5219 u60 60),Z1187,Z1187⟩,⟨Z2170,(R Z5780 u60 60),Z2170,Z2170⟩,⟨(R Z2967 u60 60),(R Z7319 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4336 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1407 u92 92),Z5378,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2435,(R (R Z6458 u24 24) u88 88),Z2435,Z2435⟩,⟨(R Z3180 u64 64),Z7536,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4547,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5500 u60 60),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2602 113),Z6842,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3372,(R (R Z7662 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4823 u60 60),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5677 u38 38) u60 60) u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u127 Z2822 127),(R (R Z7176 u24 24) u88 88),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4006,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u93 Z1292 93),Z5253,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2199 44),(R (R (R Z5814 u38 38) u60 60) u102 102),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2988,(R Z7344 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z500 76),Z4403,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5418,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2506 113),Z6546,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u127 Z3246 127),(R Z7578 u92 92),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z883,(R (R Z4600 u38 38) u102 102),Z883,Z883⟩,⟨Z1712,(R (R Z5533 u38 38) u102 102),Z1712,Z1712⟩,⟨(R Z2652 u60 60),(R Z6882 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3451,(R Z7688 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1088 93),(R Z4856 u60 60),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5714 u60 60),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7227 u24 24) u88 88) u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z336 103),Z4198,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1330,Z5293,Z1330,Z1330⟩,⟨(R u44 Z2247 44),(R (R Z5982 u24 24) u88 88),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3026 127),(R Z7490 u92 92),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u76 Z542 76),Z4463,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1504 29),Z5441,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2523 49),(R Z6753 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u127 Z3300 127),Z7607,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z929,Z4650,Z929,Z929⟩,⟨(R Z1786 u39 39),Z5570,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2672,Z6963,Z2672,Z2672⟩,⟨Z3496,(R (R Z7731 u64 64) u92 92),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34834 ok34834)
