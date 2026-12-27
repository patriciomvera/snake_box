import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s13446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9076689904751377694788) (lf 57349) (lf 57349)) (lf 4362575925) (lf 68727329415253) (lf 139649520484396)) (node (lf 112159649513604) (lf 57730333745223) (lf 14093884496544902529086) (lf 2031712)) (node (lf 99517413499013) (lf 778333) (lf 3391835) (lf 7305793433487435923464)) (node (lf 16040452263) (lf 7047274535) (lf 17047249022) (lf 7231871364596804927524))) (node (node (lf 2483101701) (lf 8523341871) (lf 139104664330421) (lf 116560312827956)) (node (lf 14161191059) (lf 12249124504285601153036) (lf 3482023) (lf 7822320302841473335342)) (node (lf 8486322024707295297670) (lf 16980353237) (lf 3457393) (lf 747674509863337996)) (node (lf 8929043885775664726162) (lf 13282160193960349040680) (lf 116561319559252) (lf 9076689887159191650340))) (node (node (lf 2617319431) (lf 1614019) (lf 140204444672231) (lf 13422362688)) (node (lf 1499287) (lf 14295916691) (lf 3326247) (lf 6124985639985762959368)) (node (lf 11342749833) (lf 1990885) (lf 3473789) (lf 7231862348601457147924)) (node (lf 65424767508519) (lf 68726792233005) (lf 13422362640) (lf 8781532975879558823974))) (node (node (lf 9740205152082650513412) (lf 8412670172895966150788) (lf 16712114409) (lf 13691125836)) (node (lf 1564815) (lf 1098999269653250196) (lf 3547567) (lf 9076536749378697986056)) (node (lf 11068532865973856059404) (lf 7315693637) (lf 13423370312) (lf 1098959680723943444)) (node (lf 1405154423445291048) (lf 16040943791) (lf 98967321215016) (lf 1107993268392067128)))) (node (node (node (node (lf 1106053) (lf 1098986069003272260) (lf 1106053) (lf 1106053)) (lf 8389107765) (lf 136905641320661) (lf 112161863598126)) (node (lf 1171471) (lf 48933166948361) (lf 17114783935) (lf 16912449648)) (node (lf 8412526037914533249156) (lf 104576584825608356753915930) (lf 3473761) (lf 9076680864566774104072)) (node (lf 11745468585) (lf 6912794663) (lf 1144009973803499566) (lf 8781397866791225835556))) (node (node (lf 2483200005) (lf 1564847) (lf 2023543) (lf 16644472884)) (node (lf 10182981059645083369476) (lf 14832738445) (lf 3244303) (lf 7896107282434980642868)) (node (lf 57727112241189) (lf 8523620447) (lf 3277173) (lf 7305793435686459179020)) (node (lf 64325255864341) (lf 136904835899561) (lf 117660831318102) (lf 1107975676206186532))) (node (node (lf 4764917767) (lf 97926681115941660810297348) (lf 136905775440055) (lf 786496)) (node (lf 14429905047) (lf 1744981) (lf 3359023) (lf 666607517547266056)) (node (lf 1044928033423917192) (lf 1990887) (lf 3506559) (lf 9076536755975767752724)) (node (lf 93696104730989123407855654) (lf 139104127590605) (lf 786448) (lf 9076689888258703278118))) (node (node (lf 13490004101) (lf 98531217821732469624815622) (lf 2072827) (lf 117661971955796)) (node (lf 319523) (lf 65426780905495) (lf 3162439) (lf 747672310840082440)) (node (lf 11611185293) (lf 6778560549) (lf 14228676692) (lf 891794095985967124)) (node (lf 516139) (lf 17114718383) (lf 138549740404776) (lf 127550328864824)))) (node (node (node (node (lf 1597573) (lf 1098987168514900038) (lf 1597573) (lf 1597573)) (lf 16980091053) (lf 139104933028069) (lf 11677859886)) (node (lf 11745222795) (lf 128106595131529) (lf 17047716088) (lf 810742495222071340)) (node (lf 88859811120682653817520134) (lf 137453719142602) (lf 3162467) (lf 9002902895471056437256)) (node (lf 1409192) (lf 15638257831) (lf 1144014371850010678) (lf 90165859516452))) (node (node (lf 11074084997) (lf 1441187619047702584) (lf 13798732086116386390102) (lf 109963377180726)) (node (lf 14295408773) (lf 1958031) (lf 3326229) (lf 9371900862525073948744)) (node (lf 31338833158153) (lf 193520556818524) (lf 3252619) (lf 738668410120208398)) (node (lf 103915996881045) (lf 1049465172316979368) (lf 138551552344160) (lf 891803990382542886))) (node (node (lf 11208302727) (lf 125907571875973) (lf 140204310323415) (lf 17046683712)) (node (lf 14429642887) (lf 64327135043605) (lf 3359035) (lf 675614716802023432)) (node (lf 11611234443) (lf 1925315) (lf 11544059948) (lf 747678907909849108)) (node (lf 1107989974220161190) (lf 1135037413930401964) (lf 17046683664) (lf 1098969576328855590))) (node (node (lf 1006739467) (lf 15503909063) (lf 2072701) (lf 138552693194836)) (node (lf 1466531) (lf 135254360342678) (lf 3293511) (lf 9076545756577952743432)) (node (lf 1433647) (lf 16443613413) (lf 1597536) (lf 747680007421476886)) (node (lf 1548467) (lf 202317723713640) (lf 100067101294636) (lf 135247849783352)))) (node (node (node (node (lf 1597579) (lf 1099005860212703320) (lf 1597579) (lf 1597579)) (lf 4362592303) (lf 136905641205941) (lf 100067638165556)) (node (lf 9346855575561) (lf 13758980235) (lf 3187075) (lf 7379508373079091216430)) (node (lf 100617059360903) (lf 8389402717) (lf 3244397) (lf 1098953083654438920)) (node (lf 12148170899) (lf 16577781927) (lf 13087146048) (lf 7305793448880598712356))) (node (node (lf 11074183301) (lf 175926223011896) (lf 13798732086115580952630) (lf 12214730806)) (node (lf 1237139) (lf 1671368) (lf 3260709) (lf 1130512371275055172)) (node (lf 11342766245) (lf 942183) (lf 3187075) (lf 1107963581578018830)) (node (lf 1098977826827436180) (lf 1941613) (lf 11677319184) (lf 1098969576328593446))) (node (node (lf 13356032135) (lf 125908377182341) (lf 9150697582724241866934) (lf 139651399532616)) (node (lf 1237129) (lf 1098999269653364932) (lf 3408193) (lf 7305649318299359805448)) (node (lf 8633859947400709554314) (lf 8929278100447367282850) (lf 12215148598) (lf 891794094777892884)) (node (lf 35737953558581) (lf 69826572574767) (lf 112157702848528) (lf 9076897053841562697766))) (node (node (lf 1155085) (lf 1646665) (lf 16980549853) (lf 16644751446)) (node (lf 88255274414891845003001860) (lf 53332287348809) (lf 3211609) (lf 1044909887320424456)) (node (lf 11142328850567594852390) (lf 16443547813) (lf 2031811) (lf 882787996242837526)) (node (lf 1466539) (lf 16443662547) (lf 11543511084) (lf 891820484265033796))))) (node (node (node (node (node (lf 155655) (lf 1044942872669519940) (lf 155655) (lf 155655)) (lf 4362575917) (lf 68727329169461) (lf 98967723868206)) (node (lf 918828891447050372) (lf 48933166964745) (lf 14093884496544902398014) (lf 16912449632)) (node (lf 125906229502117) (lf 778315) (lf 3318163) (lf 882780299661443080)) (node (lf 12819226767) (lf 7449927751) (lf 94568939520044) (lf 7305658340891777351716))) (node (node (lf 4630585349) (lf 12819292335) (lf 9298276040563618513108) (lf 117659824472116)) (node (lf 12013723795) (lf 15906480325) (lf 3547567) (lf 900818886352961588)) (node (lf 1384489) (lf 16980353229) (lf 3482023) (lf 9076545758776975998988)) (node (lf 1482805) (lf 136904835915977) (lf 1144030866671910996) (lf 1044925280483475492))) (node (node (lf 4764803079) (lf 1630403) (lf 140204444672215) (lf 13690830912)) (node (lf 1761431) (lf 16309215443) (lf 3391789) (lf 666607515399782408)) (node (lf 15637749925) (lf 1876163) (lf 3539325) (lf 7305649324896429572116)) (node (lf 65424767508503) (lf 110016824868412175078228012) (lf 13690830864) (lf 9002893904764476096550))) (node (node (lf 11342520455) (lf 56630687899719) (lf 136905708437736) (lf 16644669516)) (node (lf 12751913102) (lf 1761367) (lf 3195205) (lf 747672308692598792)) (node (lf 11611234469) (lf 7315693605) (lf 13691543628) (lf 1107966880112902164)) (node (lf 516157) (lf 17114718439) (lf 109962437656616) (lf 108857557303352)))) (node (node (node (node (lf 1138821) (lf 1107993268392230980) (lf 1138821) (lf 1138821)) (lf 8389107757) (lf 136905641320629) (lf 116559910174766)) (node (lf 9961448974183116652550) (lf 57729259970569) (lf 17114718399) (lf 17046683760)) (node (lf 1368103) (lf 1810643) (lf 3490145) (lf 891787498916200456)) (node (lf 11678351528) (lf 16040927463) (lf 98966986031156) (lf 9002758795676143108132))) (node (node (lf 4630683653) (lf 17114325167) (lf 69826975260727) (lf 138550545711156)) (node (lf 12147925139) (lf 15906480269) (lf 3457297) (lf 954873077803057216)) (node (lf 31338833174537) (lf 8523604055) (lf 3309941) (lf 882782498684698636)) (node (lf 64324987297813) (lf 128108474212521) (lf 1135024766928781398) (lf 9003083054849314373668))) (node (node (lf 4765048839) (lf 97926681115943859833552900) (lf 136905775308983) (lf 917568)) (node (lf 12282159251) (lf 64327403610181) (lf 3391797) (lf 9002677715489687502856)) (node (lf 3154485291) (lf 1892547) (lf 10939531331) (lf 747678905762365460)) (node (lf 135801968418967) (lf 139104127590573) (lf 917520) (lf 1044926379995103270))) (node (node (lf 110512261111941) (lf 12027736550504384708614) (lf 2089211) (lf 14227865684)) (node (lf 1351843) (lf 135804116066455) (lf 3211591) (lf 8560036922513145774088)) (node (lf 15906218149) (lf 16443580645) (lf 14362632278) (lf 9076897043945958047764)) (node (lf 417835) (lf 1144045712696983726) (lf 139649252048936) (lf 129749620555832)))) (node (node (node (node (lf 1204359) (lf 1107994367903858758) (lf 1204359) (lf 1204359)) (lf 138551150149804) (lf 139104933028053) (lf 16644423726)) (node (lf 11745222791) (lf 1044945627757707400) (lf 2081020) (lf 7822230229749414133804)) (node (lf 88859811120685952352403462) (lf 1810525) (lf 3195235) (lf 9076689871766028861448)) (node (lf 1466419) (lf 16577847527) (lf 109962102112320) (lf 1044925280483213348))) (node (node (lf 13221568645) (lf 1441187619047702584) (lf 13798732086116386390070) (lf 112162400469046)) (node (lf 14295670933) (lf 16040648847) (lf 3178789) (lf 1130511267736879112)) (node (lf 57728185999397) (lf 193520556818520) (lf 3277175) (lf 747675607227482126)) (node (lf 846776247694688404) (lf 7449976939) (lf 139648916504672) (lf 91265371144230))) (node (node (lf 11208351879) (lf 125908377247941) (lf 140204310323383) (lf 13422690376)) (node (lf 14429905047) (lf 102762974726248130400632852) (lf 3391803) (lf 6125057697579801018376)) (node (lf 15772000427) (lf 1925283) (lf 11678277678) (lf 9002758786880050085908)) (node (lf 1107989974220161174) (lf 1135037413527748780) (lf 918828887084204048) (lf 1107976775717814310))) (node (node (lf 9597722763) (lf 14430036103) (lf 14020088513050675216444) (lf 139652204838996)) (node (lf 1351717) (lf 135254360244374) (lf 3342663) (lf 882780298319167496)) (node (lf 61026049810471) (lf 15906676933) (lf 1335408) (lf 882787994900561942)) (node (lf 1548459) (lf 202317723697256) (lf 112161729380396) (lf 1099009158747635768)))) (node (node (node (node (lf 7158066364012550996100) (lf 1108013059601662040) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8523358271) (lf 136905641074869) (lf 12080119860)) (node (lf 149534722342924) (lf 1925323) (lf 3285391) (lf 819750793988456494)) (node (lf 127005875364007) (lf 8389369941) (lf 3285391) (lf 1107960283043397640)) (node (lf 16308936883) (lf 15503777959) (lf 963882483530252364) (lf 882795692824231972))) (node (node (lf 13221666949) (lf 1597507) (lf 140204444672243) (lf 16644489270)) (node (lf 12282159251) (lf 5839167571) (lf 3309861) (lf 138001863344196)) (node (lf 128104447402149) (lf 106994141370981130044981282) (lf 3219847) (lf 882783598196326414)) (node (lf 1098981675319459988) (lf 68727060930637) (lf 12080021520) (lf 1107976775717552166))) (node (node (lf 7305658333200028598407) (lf 7822338331541218279556) (lf 9372058511608756486326) (lf 116561923440716)) (node (lf 1220745) (lf 990909030104334484) (lf 3473729) (lf 738665111585325064)) (node (lf 1417261) (lf 7315726437) (lf 13087719478) (lf 81369766494228)) (node (lf 31339772813353) (lf 13503521126143666995246) (lf 1135019264605519888) (lf 891820483057057848))) (node (node (lf 42334217707533) (lf 48933166964805) (lf 16980549821) (lf 138552827412566)) (node (lf 99517413531813) (lf 53332287332425) (lf 3277145) (lf 1071931485487300616)) (node (lf 11142328850567594852366) (lf 15369543845) (lf 16912769148) (lf 891795195497594902)) (node (lf 2056371) (lf 16577880243) (lf 11543642156) (lf 8560181070686570725444))))) (node (node (node (node (node (lf 548871) (lf 1062957271447437380) (lf 548871) (lf 548871)) (lf 8389140541) (lf 13724936101522781798484) (lf 100067235512366)) (node (lf 112161729912970) (lf 57729259986953) (lf 14093884496544365527102) (lf 17046683744)) (node (lf 8412526040113757855906) (lf 1007711) (lf 3375457) (lf 8560172030501967134728)) (node (lf 131403384938639) (lf 7986798663) (lf 95668451147822) (lf 747687704002871332))) (node (node (lf 1409392645) (lf 1564855) (lf 9298276040563618513076) (lf 12080382004)) (node (lf 945853788350218387) (lf 13758931085) (lf 3178761) (lf 1135006070465888308)) (node (lf 31338833174565) (lf 138553297895628) (lf 3178869) (lf 76971719983116)) (node (lf 31339638464533) (lf 136904835915945) (lf 117658683703382) (lf 1071946878650351652))) (node (node (lf 4764852231) (lf 1663171) (lf 140204444672183) (lf 14227767360)) (node (lf 12282159239) (lf 14430134419) (lf 3457325) (lf 7231790284410349322248)) (node (lf 128104447385737) (lf 1876131) (lf 3359103) (lf 738671708655091732)) (node (lf 65424633258023) (lf 139104127639757) (lf 14227767312) (lf 891803991590617126))) (node (node (lf 13490004103) (lf 47833655336967) (lf 1024123) (lf 138552156323916)) (node (lf 1335331) (lf 65426915254343) (lf 3260741) (lf 7231871349203642138632)) (node (lf 11611234445) (lf 7852564549) (lf 13691805772) (lf 882786896731209748)) (node (lf 499739) (lf 140203773452463) (lf 11275075624) (lf 1098987168514752568)))) (node (node (node (node (lf 1204357) (lf 9003083072441500418116) (lf 1204357) (lf 1204357)) (lf 12685058221) (lf 139104664576213) (lf 117659421818926)) (node (lf 11745222795) (lf 57730333745161) (lf 1148555360443678910) (lf 17047683198)) (node (lf 30239724216359) (lf 1810635) (lf 3514795) (lf 8560181037701221892104)) (node (lf 1425580) (lf 16577798375) (lf 100066497658934) (lf 9076545771971115532324))) (node (node (lf 4630814725) (lf 2089151) (lf 69826975162423) (lf 139650057355316)) (node (lf 14295408787) (lf 8707854107422429315212) (lf 3522833) (lf 963880277192015936)) (node (lf 57728185999399) (lf 1585320401457348696) (lf 3342709) (lf 891789697939456012)) (node (lf 93091568025198314593337364) (lf 136904835670185) (lf 10939662432) (lf 9076897052742051069988))) (node (node (lf 9597689991) (lf 117111747322053) (lf 140204310421719) (lf 2031680)) (node (lf 14429642899) (lf 48933972254741) (lf 3359031) (lf 9076464691784659927048)) (node (lf 7181033515) (lf 1892515) (lf 1335312) (lf 7231871355800711905300)) (node (lf 135801968320663) (lf 139104127393965) (lf 2031632) (lf 1062940778773020710))) (node (node (lf 13490266249) (lf 14430052551) (lf 2056435) (lf 14227996756)) (node (lf 1368227) (lf 135254360342726) (lf 3227975) (lf 8781397851398063046664)) (node (lf 12684992653) (lf 15638241477) (lf 14362894422) (lf 738672806019235862)) (node (lf 94905178124558540946620442) (lf 62129856946281) (lf 95669054717996) (lf 130849266401336)))) (node (node (node (node (lf 1597575) (lf 1062977062656868440) (lf 1597575) (lf 1597575)) (lf 1564735) (lf 139104933028021) (lf 138550143057966)) (node (lf 1171591) (lf 1663051) (lf 2081016) (lf 9297969755648862617644)) (node (lf 100617059377319) (lf 6510321749) (lf 3260771) (lf 1044909887320686600)) (node (lf 3691421747) (lf 16040911015) (lf 116559171977280) (lf 1098968476816965668))) (node (node (lf 10000375941) (lf 175926223028284) (lf 13798732086116386258998) (lf 116560447045686)) (node (lf 117110136283269) (lf 130855441318030) (lf 3195173) (lf 1130512367248523272)) (node (lf 57727112224777) (lf 193520556802136) (lf 3309943) (lf 9076545759876487626766)) (node (lf 1098981675319574692) (lf 16040960235) (lf 11274616848) (lf 1044926379994841126))) (node (node (lf 11208417415) (lf 117111747289221) (lf 140204310192311) (lf 16644636744)) (node (lf 1237141) (lf 134704470319301) (lf 3350935) (lf 738665109437841416)) (node (lf 11745452171) (lf 1990851) (lf 12080930868) (lf 9076545763175022510100)) (node (lf 1107986125593821334) (lf 1957999) (lf 94565516541968) (lf 9003083055948826001446))) (node (node (lf 11476787339) (lf 15503777927) (lf 14020088513050138345532) (lf 14362083414)) (node (lf 88255274414894044227608610) (lf 53332287348821) (lf 3539277) (lf 891787497708126216)) (node (lf 61026049777679) (lf 15906676901) (lf 1597552) (lf 1098960780235571222)) (node (lf 1564851) (lf 7986913395) (lf 116559775957036) (lf 1108016358136594488)))) (node (node (node (node (lf 872488965) (lf 1108019656671527000) (lf 872488965) (lf 872488965)) (lf 4228309039) (lf 139104664461525) (lf 109963242962996)) (node (lf 149534722342920) (lf 1663115) (lf 3318163) (lf 819750796135940142)) (node (lf 8486285992611741450374) (lf 8389369933) (lf 3342703) (lf 9076897037348888281096)) (node (lf 12282388627) (lf 1908841) (lf 112163273048140) (lf 891802892078989348))) (node (node (lf 13221798021) (lf 565315) (lf 136905775538391) (lf 138550679928886)) (node (lf 14429642899) (lf 14430150867) (lf 3162407) (lf 138001997561926)) (node (lf 11342766217) (lf 1892581) (lf 3391869) (lf 6125057704176870785044)) (node (lf 1499191) (lf 68727060930605) (lf 12214255632) (lf 7305793449980110340134))) (node (node (lf 1122313) (lf 8412634141899923931268) (lf 16712130805) (lf 117661435084876)) (node (lf 10067542152) (lf 1098999269653364884) (lf 3506497) (lf 8560027915313891016712)) (node (lf 59926403915789) (lf 7047258149) (lf 1335360) (lf 1062930883168108564)) (node (lf 35737953558569) (lf 17114718443) (lf 116555749425168) (lf 107758045659192))) (node (node (lf 112711552835723) (lf 57729259987013) (lf 9335178535360133824700) (lf 139652339056726)) (node (lf 99517145063557) (lf 1549287205854937160) (lf 3293529) (lf 1098953083654176776)) (node (lf 11142328850567594819598) (lf 1892455) (lf 16913031292) (lf 1044917583902081046)) (node (lf 1126004373065187498) (lf 9224480056519836713138) (lf 16644407340) (lf 8707755023276515573828))))) (node (node (node (node (node (lf 286739) (lf 1071964470836396100) (lf 286739) (lf 286739)) (lf 4094074925) (lf 13724904574675183108148) (lf 11677466670)) (node (lf 112161729912964) (lf 57730333745221) (lf 17114783983) (lf 2031728)) (node (lf 8412490009117514285188) (lf 778267) (lf 3408225) (lf 9002893888271801679880)) (node (lf 8781505959233624260750) (lf 7986798631) (lf 107214061436974) (lf 8560036937906308562980))) (node (node (lf 2483134469) (lf 17114325175) (lf 9150688575524852891828) (lf 12080513076)) (node (lf 1220629) (lf 15906611405) (lf 3211529) (lf 7822320306140008218676)) (node (lf 22542605918217) (lf 6510338135) (lf 3195253) (lf 1107962482066391052)) (node (lf 64325255864357) (lf 136904835899593) (lf 117660831187030) (lf 1098968476817227812))) (node (node (lf 2617434119) (lf 1728707) (lf 136905775440087) (lf 14362001472)) (node (lf 14429642887) (lf 8929188018558074372242) (lf 3522861) (lf 7305577260705321746440)) (node (lf 15637749897) (lf 1925351) (lf 3383707) (lf 9002749779680795328532)) (node (lf 65424633159703) (lf 139104127639725) (lf 14362001424) (lf 9002902911963730853926))) (node (node (lf 11342520453) (lf 12027736542807803314182) (lf 1040507) (lf 139651667968076)) (node (lf 303139) (lf 48934106488855) (lf 3293509) (lf 7305658325498614562824)) (node (lf 12684992677) (lf 7852564517) (lf 14228414548) (lf 9076680871163843870740)) (node (lf 1007677) (lf 16040911023) (lf 16644374568) (lf 1107994367903711288)))) (node (node (node (node (lf 1335429) (lf 1044943972181147718) (lf 1335429) (lf 1335429)) (lf 16980091061) (lf 139104664576181) (lf 11677728814)) (node (lf 1171595) (lf 110514274869385) (lf 17114833145) (lf 139654889193596)) (node (lf 88859811084653856798556166) (lf 1728715) (lf 3539297) (lf 8707754990291166740488)) (node (lf 1425576) (lf 15638257863) (lf 107214598438966) (lf 891802890870915108))) (node (node (lf 9463472261) (lf 1441187619047702584) (lf 69826975031351) (lf 12214337590)) (node (lf 12147925125) (lf 1630351) (lf 3195157) (lf 138546787516480)) (node (lf 57727112241161) (lf 1585320401457348696) (lf 3211639) (lf 1044912086343942156)) (node (lf 99517816152213) (lf 1117020816129425608) (lf 13087146080) (lf 882796790993584166))) (node (node (lf 10134560903) (lf 117111478853765) (lf 140204310421687) (lf 16912449600)) (node (lf 12282159239) (lf 64327403610133) (lf 3178809) (lf 675614714654539784)) (node (lf 11745468587) (lf 1990891) (lf 13087604776) (lf 7305658332095684329492)) (node (lf 855784546461073558) (lf 1135037413930598604) (lf 16912449552) (lf 1071947978161979430))) (node (node (lf 900812293645844612) (lf 15503794375) (lf 2056427) (lf 16644735060)) (node (lf 1400995) (lf 118211594469526) (lf 3260743) (lf 9002758780282980319240)) (node (lf 8707709974640019669132) (lf 15638241445) (lf 1335392) (lf 7305658333195195957270)) (node (lf 1564861) (lf 202317723713644) (lf 98967589650476) (lf 134148203937848)))) (node (node (node (node (lf 1335435) (lf 1071984262045827160) (lf 1335435) (lf 1335435)) (lf 4362592311) (lf 136905641205973) (lf 139649654702126)) (node (lf 1433743) (lf 1679563) (lf 2064632) (lf 9371756731943835041836)) (node (lf 127005338443943) (lf 6510321741) (lf 3211625) (lf 1062924286098604040)) (node (lf 12282405043) (lf 16577781959) (lf 10939531328) (lf 1107975676205924388))) (node (node (lf 11074117765) (lf 175926223028280) (lf 13798700558169410289718) (lf 12214599734)) (node (lf 954862087049461892) (lf 1679561) (lf 3227941) (lf 137997836812296)) (node (lf 57728185999369) (lf 942181) (lf 3342711) (lf 78071231610894)) (node (lf 1098981675319574676) (lf 9224444023324234301610) (lf 11543085072) (lf 1071947978161717286))) (node (node (lf 13355901063) (lf 125907840311429) (lf 9372063017957968363734) (lf 138551887888456)) (node (lf 10134659209) (lf 134705007206597) (lf 3375425) (lf 7231862342004387381256)) (node (lf 15772016811) (lf 1990819) (lf 13087703092) (lf 882786895388934164)) (node (lf 1107989974220062870) (lf 69826572574827) (lf 1135001672419213328) (lf 9076870032243798425638))) (node (node (lf 909820592747806859) (lf 8486466154191170060422) (lf 16980549869) (lf 14362214486)) (node (lf 88255274378863047984037892) (lf 48934106603593) (lf 3391829) (lf 74772696727560)) (node (lf 11142112669538808283150) (lf 16443547845) (lf 2031779) (lf 1107967979624529942)) (node (lf 1564843) (lf 16577896691) (lf 117659287601196) (lf 1108019656671526968)))) (node (node (node (lf 1409359877) (lf 8523341879) (lf 139104664461493) (lf 112162266251316)) (node (lf 149534722326536) (lf 1679437) (lf 3350935) (lf 9371765740242601426990)) (node (lf 8486322021408760414342) (lf 14832804045) (lf 3375473) (lf 747674507715854348)) (node (lf 16308953267) (lf 62129453998121) (lf 963886881576763476) (lf 9002902910864219226148))) (node (node (lf 1006706695) (lf 581699) (lf 136905775538359) (lf 139650191573046)) (node (lf 1237127) (lf 16309199059) (lf 3211559) (lf 138004279394392)) (node (lf 15637749927) (lf 1925349) (lf 3416479) (lf 738671706507608084)) (node (lf 31339772698647) (lf 62129722466349) (lf 524304) (lf 882796792335859750))) (node (node (lf 9740205138888510980100) (lf 8412670170696942895236) (lf 16712130793) (lf 13690994764)) (node (lf 1237135) (lf 1098995421161226388) (lf 3522881) (lf 9002749773083725561864)) (node (lf 11068532865973856059428) (lf 7852630117) (lf 1597504) (lf 1071938082557067284)) (node (lf 35737953542185) (lf 140203773485231) (lf 138546787516432) (lf 1098986069003108408))) (node (node (lf 112711552835717) (lf 40136939708425) (lf 2089087) (lf 917600)) (node (lf 125906229469349) (lf 1549291054346960968) (lf 3359067) (lf 1107960283043135496)) (node (lf 11745419407) (lf 7047274567) (lf 17046986878) (lf 747687701855387684)) (node (lf 1548349) (lf 2007157) (lf 138550008840236) (lf 9002902928456405270596))))))
set_option maxRecDepth 524288 in
private def p13446 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8b424a42f1873a118a05ec0bd05e121262218502908b04540ea4835899205da418c14b098901de14e807686eb0dd4083424b863a11d208cc31d049503de08c80f69057086c24148278412100c239439b873607523b6c3d909091a960cb81b686e70dcc0dd4695904e11d2052c2c10149148e07d81b48a430f64290848489cb10bc241410586de041217fc2cd05fe20d401584e50a4514361b78031020d06160298184896b0b44286439b80a60e6a1bdc37b0d2903e625a80f884c30dec01e8260867f0d3c19f84268d2b00f40dd41bf834e06fa252c36b08c20eba0dfc36701f1044605981b680bf065c0e9403f8d2a044a00ec01d013200fc13384a500bd011e02381bf0221151e05e80a48a7f0dbc0834533857a0c42291c2cd049113c61bd810885cf0dec083404980920b9c24dc49b09dd0106019829100dd007e020812f003d06160c2839510850e6e0c2839a8093012427844d387ea1a9421b84ff09c90d8e19784d30a0d067e0cf83628a37055c1ac4515844e07f20e6c047039914361b2824886db0894071425d80660db412e4299853201da285c76d038e1e5a1cdc39502390b561cd8276851f0a3c16a440585121012262c20b09891386076884485c3070417043f784820fda232c0e71095092e232885c81eb039c07a40f981ce03e211ec23d0495044e074811284d308fc134410f81d2043a240c4670901120e233848288e71194239426b847e09aa23ac46508e912162338484895b138425645018a1a142a255c5230955134e29f84d283db14fc0f643098a8e0c22266c547099913fe28d85328677145419d430989fe0c22269c501061107b626981ec84cf011413346918096217a1fec28310dd0d8e23683fc804f0d8c01341e1826607820acc0ef02b10476076811c821303ac084410581d60412083c0eb020d096e120825a84c3090413043b788de0eda13bc24304ed068607881a0858f091c163447d88d211f212ec24104b9047e02a811e870f0e5c1c3454580b2151229dc241109114c619188308a3b07e40fb81d089ab02e400d42d7892a104c24942d58066090c1bb853104ba0b5c16a84f88983088c415438189aa13020e6c12d0701047e07681cd023d13de283853f09ed13c611f851c814302841884249847a0922088c0e902210e06074838109e1048602a80ed039a048200fc01f00c114d6048801a8a3b0b9c134450387d221321c3c24300ae0bac13b42e1825601041c382e089fb0ca442844f9852e0c42276c36505a2101a1edc3db0982135428e44d18a8e13440f6408b8116099a271c3f509cd0bf611e82fc866f03b434842e188720fd421b886d09810b7e16f830b05c10bf6166802b05fa13e427e853b0a06138c29a8249066e10da12fc44b05e506ee120825e8117022c0dd84ec90c3138c29d804b10c113c60df811089cf13c42738436887303a421c42678706099a34ac695098121c621d835890df010c41d486d89aa14da289c53b0a260cea273c5030a69101601182cb0d4a101424ec49d09cd2186275886090c703a40208439870e218a21ac15703f90ce621c8339086921ae01186a490bf03a41c48110907708fc1c282e504d105b601d80dc82cb05b40b281fc904320f427546a5847a0d9416582488d2b135427982668a63090c147885e89530af417843f787ee0ddc1ac41d7848220820eac1d503ea075a0f0c0e703c106ee29884a8816b03f405a81b9837607c40dc469180b220ea2a0c0c305e10f4e1e986a504161a421e9c2050402080c34a43d187a60cfc1e844c588ca0c7403d885d078205842a085230989131e27084c682f7052c0bd442587ee109207bc223039d009e073802702ba03da248c46b08d21242434c0ed02430e64090407380e602021fec2bf07f9219e27585278a76149a432c0ef02a2006a431c1c1022121861c48267847e099a29cc23f009609a225cc4b90a53146c29444e981da0e541ac44b5896a14ec25344a589d214e4252485f8066097a267c219046112f629c84e886bb039c07b41e1834a0d7401480f8810f078425e8539099d021606180e280170214005808689f7086427d440d883a10341ac485d84160f0423a485b840a0c6442cc32710af0cc411a88558a16143426e485388d20c84209847c90a30cc4242884f866a1412426c22b0919212e1ae80f688ab115424a452b85aa0b5c18844fb840a08d224dc49b09f60bf2246c46b091912be1208261056e097a001c31f062100060018001095d127624e852a90930dec01e825c908f140c27344af815212bc17e44b18a7612d224fc49f096120d628d84fa800b00140008835049121162358121072a0e64246411f8732047a421c0ed0241210605680b1003520fe18f82da907320e4198454581da0e6c09045198a621462257c545095d20f629d84e290770e6c08f44c38a7e130a41cc53d0a0d20de19182ac906b0bf427185458a7613e2290c3ef0a8a151c28f44a189421482419c0ef01e207f2418c46904220f3423e482f904e08c2265c53f099520b61228247062120ae0cb8829829e08340fe48278a7a1362412c20d02de208e07d818e90430ddc12f45118966137e29c84bc8947128c26f44998932144419d44c98a8e132240fc0fd029114f629f853c866b151c2a24239846a08de2a2854709ad078e11c81e3046d0cce19a83010665) (ReplayFast.packedGroup 6 0xc8423e446f9052061a1c9c34b0726223c00d4435812e21fc1f48503070f12e415b838687cf085c117439f873e0fca1a7c34f068e116203bc15500ed0f862378434819f0f841f383588197033c065801a8a2f11b428b46eb858a0c42268c2030469016615b805886f306cc1bc81b6899b065c44341c5844213240e240fd815e03f210ec21b046905ce10e8335099a05cc26841d3888a074a0acc15903f904ce37186d302661baa241c38b0905209e1ee882690530cdc15a40f787ea1272062c0c501ed209e1f1840e904b0364179482387d2061a34ec097030d17e615982f2839f065c0e745af809e22322c3c1c901c5147e18682b489730a5c15a4483871a12321dbc2c70621014e029864886db08a441441798972101a02ac22d00a9055e102847280e70c1c241405386da014c0bc8073043608d426b8157030a18da0bcc073043608d41db84d7032e132433f860f0bf20f640a58179021621e21dbc0730436119c11a84d7099219fc30785f90c6e0f640a581c480e7080c2fc405380e60624039805308d20db426086370bca21f426b8157866a055a039c0530d02105408e836d031e03ec28681b9076e03c40fa8197033215c430786370cfe0f6403983b907de147c0e4858680e714c403988248b0f0cd427280850ce9120606a887e82e705cc240445388360f4605981b886db1a14029848f0d0108ae20c80ff0371014e029868281fb03f40dc4121877211dc0af80f30369015609080550a5102d6210824c80a702d40c28052816b014c10280b5043608d426b83350c6e055e27284fb0ce902d62c384710346055c2298053040a17e408c8637042e08d426c853d0d0a19fc235822b06da0fa428183bd0ae215bc32f8497087611742208475052e0c4c18d866b016602d416e82df0582094c29a83d1056a01640c3458788a60642270c30b061e0ab226ac0d910ed122e078889288a7014c0c284e100a6081410d823509b214f4229811d041a08a426a81b7015615bc24544d5840a08a410d823509b214f4229811d01e2135227dc0c310fd1386342811f00a7014c238849289ab0664245c21b046a135c19a86370ae2139433a81c90109114e44b868082a711bc0a94103841a040c20c81b4838b07140bc442388520bc21cac0bf09a907ae026806e80a7014c211822d0c1e15bc27082050d3a08d426c853d00a6122c44b81b901e619fc26185f9077a052c0af405388a6089c0cb820d08d611c443c80c103d620cc0fe810b072a21dc1ea815100a6022404a80fb036605f405580af0b0e006a229c22d041a11ac419848b08a6138605580af112215c40e444538d3a081411a84d90a7a114a245c471092d114e1028897089f208c0dc417d843205f441384fa8847065c43c80c1021621dc04484e083d70834113819708d614a40608833088a114c227887700a603ec28681b3015602bc05981c90686108a0e4c095091505ce0f58173039114d60498534823b040405781b880a721e40608053023913862fc860f043213ec0a5883509ad0616060887e82af125c0ab86250d0a06140c68529088a122422f818f01f601b409081488917023c00d412182421384029c05310ed06163128685090e06141d3841908c50616342862502ae122c0c64055830a138402a80e28917122c243846b0b5e21741d6818e90bb081434e823509b214f444b84628b5f08340cb81d303a20e5402a811d01f614341d681b3081616bc06b885e8b5f0e54076835902a7054c0fe4157892e16bc342862502ae140a1e8c1f903e6146a0abc45d023e055c43f819101fe03540dc43b783f207cc0da4157823e15bc04b885d10e2055c14d83d1076d2176122885c8b5f0fa4342449d893a00aa083c039020d16b62d685af06b1225e1ff841b08e60c6c335411f87d2047a444c4750a8722242a1411f845614a40a7809710fe062408f8186912b0a6c1db48938332006a039c07311230354071488f82aa061a28dc8330a3607f201bc0370a7d1a7610c82170d39145e0cd81fc86830d0419e845881eb145c25880f4911b013443b415980ea0562294c22d09190cee20385290675222e1f2835890d70f0443544c5842e20ba08cc205023213142a181e91113128c11a4887844a07f2125c3bb0495221605982de8893065c06081d2849b093416f411b86b210fc08d81d0887f10fc224835890d701ec0b048278992135a3b6c26d05e51486110852089fb119c27e406185060182045c0450115148e110876c817b0b1405e450d841a148a00fc28d003d139610f84e4896b0c6c41342e7851221aa015c02b09690b5601e82e685230514286425d8522097202cc05905a9220e18b833089cb0cac2724881840608ba43fc229012e038a424c329065d0db6424849681a7034c1b641c5866a12142408307038a134243ec1dd03c50e6e116848d01820e6c43b487b865e213e427848290f3030411281ce90e311044384877845a038a028c051027a01ba43ac31f052e14ca439c3d7086120e641c847489db0a8c29d43d1856e0f421bac03d06e9127624e84ec86eb05ac1ba486f86de050c1d8486d88860bb2274c0c90896074a134c04304d10ed61da84e890bf0904121829280c3010c0988060880b0d9420243db87b6043a42ec24305692146172849b1075103e207841f06b121361a4833d084d12b6256850e9097)) (q (ReplayFast.packedGroup 6 0x1adc01084bf096206fc25288088117021c1a1834b0482090c13182790115008e1a182410486021c131834b04f20ebc22f82410486021c131834b04f204ec01184a51021008e121813b1026021c12087f900460d2c1318279024604fc43787c50f3a1cac35b413b8482090c043826304f20d441a5834305060a241d783b10b86117c25288010ffe04ec27482f702e61c1c1e782650ff904ee1fa812305120a0c121824105f20bec17087bd02761e640108367037e069c0bc4263850a0a0c14682890ff505ce2098172810f09e41a582430482098c043828b094a1c52043c24304c60d2c13c808704f60a1c252870c84cb0d441a5834306aa16b42ce83bb0b61098e043835106960d0c121835505020b8c131827b05f20bdc2d6870702e616741e785b107761c3a131c28104f20d2c1a18243002a09041458715075e0b4413181bd04ca1c1c22f85bd0e3610bc0e085a30dd2140c421426584c60b4413c834306960904121828b0e2a0ebc140826502e6117c247871b085e168a132c35106860f3c2ba857d0e2e0eec2b2426386860d2c13c824104860a2c38a83af08be0d0c1a582790482090c145871507621bdc1688123010e1c641b282810e160994131871b07ea145423f84330a5e14dc2938381080e10e40d386e902761b6a28ac24104861a5416c8493048a091c191831085b309e415c41738482091c0b942d18e32021c16886c904f20d0c1a5824104860a2c38a83af0502117c121870b0e360ba406a86d0850315b4140824104860a2c38a8343069609e41d782430a290a0604383510686090c120824704f6166c17b870705b20c841e782810e1d166e1a1834b04f2090c043827b050e1c341d78515848e117c17642f78a2a169c17b85a089d3090c12382ec8503166c2d483bb0b55021e13c83430696090438182430e020a0438283b1027e21bc37284e904821bcc13c834306961c0c121870105021c141d88123075e117c25287090b6a021a04cc24101311cae28881be810f070404345bd848609042de86f68e53090c123886c8e0f0c7c43846bb8486090423ac3ad00da0a4a04cc6bb1059022e22f83ae80e301c404c808a82231084088442584160ef418c847486e311741b884770849092601682488daf0e5c1fb46bd86f60b2442846b987ea20ec433840680030b940008850800b0b9400288508057218401546b78256218a35ac46908d6124a037c27900dd12761fa849c8d6711b4235839908ad0e861ad83ed07411a5634a86b70d7a09fc35d46958d2a1acc14186b88d2b09ec14486b48bb7176c13e82810d75176e35e82870d7117662ec827d05021caa2ecc729050e1cb22e7c3bb10710f062e785df078217622e7c3bf077a176a1c2c2e5070a10da24ec1a9093913f61ec84fc8b97082c1de883880070a5c0014169807600cc06e4087810e1a4201bc14302d200da29cc3890a7117161c184988b871f8c3ed82890de917061948893105516f6379827b0de916d638381a70de513a636b827b0db11076194884e8223065c0884301840a0ef434a84d083a3105445141158602170c2e783150b8a16fc20e85d10436173420985310b6e080c2e581d10b82173c2e183150b8a173420985310b6e16fc2e58203083a174410d83011052214c2dd81f103de077c0ec85b50b7a13a408a45c18b9e170c18a85c508d2170443a85c68b8316fc2e785c3062a17142e684130a6216dc101841d0ba2086c11884dd0a020adc2e0842385f20cca20ec5cf091e17320e5c1cb09b904562e38239022907461dc823509ae136c19a84a11056108c1f941158a46139441585b90b7a10a408a81d0816b0f2420e847c812302cc05a40618042018203bc09100ed20e618c88388d37087c34d469f8436086410b869e8b3f032412f451585f20bec2cf42778156145202bc05704ed229619488569147083c23e489391261522427c84f06612286194882a91030894440489f83ea07bc0da489d8652086c101885691230ca410d885690f7224419947b5843613f22e7c3190b9d170e18b85c28f270ca41984285850a200c13f880e85170a14381827d0e150a16142828b0ff11e1e102821c8a2b0b1428a46f98432134236ec20304391b5610185fc8ccb085c2a145ff862e0c5432d43b7865221ea0fdc19903f6066c1db454781d603b40a445158332151a09bc319062e199209ac319062a19c2099c203040a17fa097c03103d504b623581970a2904a636e812d025e04a409a8132825b1b7409b812d026504be36a812f0efd1b7636e86f9024a04c409946f98f6a049c37c46dd8f261e1c09586dc9137037c06e4899815e02ac0e4489781860bba449c5010661150e102854302ad224628784a303c5223e18782b4839714041994013840608142eb40098026002405b40a38396028c0d0c3fb034105ce19082d880e70cd4233807302e522361008234887b10f416182ec83db052c10381ec84e3111c13882f2911708440fe417d888a1232085c10b02f9221e209853091030304071418183b2220202cc18100b212e20c9c0c110ed05de0a5821902ee07b4085819310f1220610b8880873711141cd44f186de0422204c4170812217a040c03101b9005e01e84f0801f005c007808090e3091c12082d882bf080c0af485f87be222a42ec2b504da0ae241ac1b7007206d2414c20f0842) (q (ReplayFast.packedGroup 6 0xca4290400f81c208a40768215044a007c039821100f212540078323079a03640e88853031e151c02e806d013e12ac26d8509066603940f182630aa9007e2c680ed0b66014c2c58597040216140ec822f09ae0cd427285a500e608441a9834d07d6007c186832310b90536100885681db01cc108827c81b311f4230849480e7157403980d9086a063206cc28101b2086c10b859081b311a40a6883303fe06340c8857301da036443f40ed846a136c25080ed01de03ac0a4839d07e20f5434e414d84520632072c59505f6164a039c07304fa0994107822d01da03bc072809b0112208c0c640738ade11a40398229106607fc2b183170aba22442bf40738ac6154403982030ab901ce2ae831700e60a1a072c5550956136c2a880ed01e2157443c81810ab101ce10d82190b11007e1a9834d02e20fac1a280ed01ca03bc1ab80eb0b2e152c2d6858d0b66014c1ec84670b1608040ca81d9046a135c26c84db00e6071426584ab094210ac216814d0296160c1f783f107720d6c23e816f0a260ffc03c84a7035a1fb43db801f013d09ee116844301860214118c5f90a5106d62bd82810ab215dc14182310ace0c6c10b80f101d6150c12283ff080615540da820d04f615ca118c429042e081407584530aaa15bc0ec83190462135c19a88a10afe110c42c856a850715dc1408559042e15ec10280eb0506114c2aa81d9050a0ffc11884db0942118c1ce857309260fc41ea8528850f22942bf42858ade0c642aa81d9040a131423942838af6159c18d82810ab2085c07880eb05060ffc2018555036a08342a883010ae50a0e2bd856706360a042ac86650af50a0607680f110f109fe18c854284fb11ac116883284f715ec1de855084f31d443a982cb0e9909ae0ec81e284cb154403d856284c715640ec855c84970f042e985d50776175a124c35f0d710276256809c83e30c9c0f8424788a2113409e4245840a2222121c0b30045090613682ee847b0bd415d832d09ee0b4a11dc3e307ba04f2034c38d07f604f2032c06900ca006a119c369059a09220f8c315065d04b622c812d08ad0046008848a83db004444c40cb8022032a0f0c0110729033e00880ce83a7004442f41cd802210220e4c011104d06fe0088586837b00440e44179802214d20b9c0110a35057600883b48237004408d415b802210fa0abc01110810516008840e82830044432413f8022103209ec01106b1006e008801a827708fc2e240198062006204cc3d70a25022e0f684d8805b00b4269401583f207cc0d94011802a15e400881730af900562b8813b002a15a417a856c802b157c04c813b0b02086c2b8808b10920edc282850f08520cd42518015044a030402f888d0aad04ee1218247112d048e1948522821f088427e4109843208d204cc0990af103d6102824a81330044247857c81170c542b4408790aa08ca041c225089101be20d888480a3105410781b6808f065c11381d2804f082441784b4804703ec0dc40118022157a00ac55b0b0213942b640118022155c00a86bb040a008c2a781df07ce08cc2ad821b004d0116283853d0969008e26e8501004615c42b6831900530c9c1984011804609042b8856d06320c9c00884d909ba14f42808157065e0ffc17a88850ad1004600885610d76153c102802903ba0f9a014c55b0f0e00442b086bb004f0e6c2c0402380461ca42b8858106520814123802707ce135c19a882b08521502013c01103ba153c35d85608047090c2cf855a8033051408440158ac2004613c80230022090c12082470572036406d883f05de0bda008c0150046051c043801500460904023827d002205043cd4011804e056c04c8241010e011c13e88050116090c0088245048e00640ae80830bb1009e0438241004e011c13e873b008a0dfc0118015024601bc3cd802908ca12cc25e826b010e090413e801500460b8c028880b05d203643bc4029848200a409d405182460904028813d0f7d014625984df008a0dfc1a583550482043c3488175037a201c243845a808f022c1208099010e0054091802304f20044401881506c2050402887e90f461f2c016838901ea0d7425984df008e03643be40f580220914123801902b60574397808381060aa4188402781ea009c1588816804f090407a8803013220541b080230116021c00a812304f20d2c11d801106aa0e0c1d9814100a21fa43d187cb0572039c016804b053e20b4154872f02ba009c25984b70976137c25e84990a32211c348843904d60f0c11e81bd10360b8c200845908ba206207ac2790046022c1208099010e0054091837f04fa201409f82b1105a201c1f6813d02821f743cd818d0b32056c07a858f10f20ae40f881f9055205ba07ac35b03b203d41d0413f810e09f4120813f0562201a09fc17101320904043827d100a0dfc011801502460fb41d9813d0f7e012c1ed409981320b641538015004609141238311028e1afa04cc2d9054e021c13e80988277036c3b2408b848609042ed86be810f008c00a8243010e04f43e24087848601bc3ce801500461f8c0a3880f01b2036c3bd8769039a14440f0406f802a0504011401580220054037802384f20d2c1a182430482021c13183b1004604ec043824304821f8c13f87dc8047048c09d82410486021c13182790696008c13f808b101604fc43787bf0f36) (ReplayFast.packedGroup 6 0xe2c1c7833d06fa0074002803300421d2c3b186c30096049c39f801706ea0dec0d1875d05920922010c0210eaa04ac366402180421b0402181310d7a1cf2010c04b05ca0fd40e08038800b0074016803d047e11840e6838d07220e2c1be82df00420014074804b00621d8c3af875705ca0fd441d8365042900c61c6812500620b2c3a0876700320a440e081670d4a03da018c12500960e34018801910a21d22010c021000b09e43aa80050e9900860258021059600ec3b186c310762084173403b809604ac42886cc80431b140958756803b00b401e8461039a0e8c1678021003a0494095803b0352010416f86a703721aac02781dd01ed00c60dc83a3074a0e441c582910062058c0b381eb0d4a06dc07b81f5021a061c3504041805a11841d183a507160e3c19e8033071a1b8429d801705aa059c29881b703ea120c249401d807a008402582cf071a0104428833d071e0e2c1c683a308c200f4016837d009200cc0e687770fea091437f80370e4e007406f87388083012c167885100561f82010c2cf007a0e341c880210f76010400287ae80830e441c687bb05ca0b3c24d838b07221edc1be826904ce1b8c0268732804300f4167802d039a0e9401d81a9004205c40c7402188c20e8c1d2838d07220e2c02081dd01ee147402781b900421a9c34c82df044601340c3404f87460e9402781670d4a005c16f86a6809f0e941a3833d0692041406b818a8083010416f86aa80831a8c0dc804f0a7500ee16781a9000100e6273883a800b0d94002402d807a08fc23081cd07460e341c8838b071e0cf41be80db0356010401c8021005a1ecc3dc86e30efe0b94073402d838601c436986e90dde069c17283f506ce00b421b86e50a5e00ec29381bb080d01c6098820b0f0900e61c58391071a0e8c0e68461007a036c0d580410d6a0e941c7833d006e00e408380d9035e06c40b180f7031e05c40e381c30de21c8c0fe807103061cd20e3c1710e3e07f40c1873300e21b8a0e1c1dd03860354179877105ca1ab2020c7d70f9e1f5402086ed0086214416482cb06f61f020d5c0db007a11840e6837d038e049409581ed038203dc06c804b045e06ac36f40d9874a0d1c19e8349007206bc06c818e83db07340e3812b024a036c35a83a5071a0cf4370803903da041a0e3c0db007a1ad423081cd074a0e341c5833d06fa08ec01b8039020e06bc0d88163048e071c3fa86ff0e4e07f40c78171030601c439c4247807a1ad41d2838b0dee1fb439281fd031e05c40c180710e6d071e01e804b08c20e2c1be883b05ca13bc27984ff0702071c21b833902260fd41ec87f2838f00f41be838b071a0e941d181cd08c2036c11d80390096071c06a80b310a21dd41bd82cb0ee508ee025823f045e091441d82e509d613bc27f80990f2a0fd41c280d50475091637f81270f2d026607481270df61bf41fa8367013210c211dc50b024e1bfc0e386ce845f08bc37b81270f2108be092812b0db5039e1fa83fd01ce0d9c10ac4eb09de144c27f887283770b2416581bb0dc9082e021813110a21e2c16482cb0f0200ec0dd40218fa61bc43c687bb00421f620f0c7ed024a1e92020c7b70dda04c43c44039807213c201ec041007a03540f0404180820e3c0e6803d0d6a0e9409581270f1e00e4278853f03db06bc1b6818e80830e3c1c881cd008200f435a83a5071a1bd43738713024a070436c80f7007213c429f80bb8982063a01ec04108c207341d183a5071a0e441c5838f007a1ec437387c70f921d3c098849d0f061ef429d8017009f0b54298820d036e07d42468492807b0e3c0e68041071a0e8c0278461074a063c281803d0dea1f943f3812707ea1e3c05d853b05aa04be298849281771f8c3f28759059e0b7c3ed86b10d560d9420282ff03a6078a01ec461071a0e441c5838f024a04ac38887130d8e1b640e0849d01ee1c0428e80bb044600f40ad818681af065c06c404f81ba010623081cd07460e941c6839107160e3c19e804101b6035c00c804f00670974026803303760c7c44782dc81af06e4032c29102c608340db81f5025e061c0c7404f809e04943d0879f0e8612743cc404f8fca1f9c3ac878f00ca1f6a020c38f07220e341d284610f621f1c3e481e101ae013c3a7849d00821ef20f0c38f071a0e443e487b10ede07540e180f683a71374280832906320cc20e6c3a50746178a078c3bb01e106ae17284e3107500fe025803e81ef0e8c3184065835603da007c00f00c90726007823a838b003c12341bf801e1b5a0dec00f03d9032e00780ca836b003c0f040e1801e0382067c00f019d06b600781d28303003c0e6417f801e07220bcc00f037d05be00781bc82b7003c0bc40d9801e03620abc00f02b5051e0078156828b003c0a2413f801e0fda09ec00f027d046e007813c8037003c00d41118402224207cc4430a5103c618e8244801f157400781b481df0c6412240ed8452007a007c00f0a990186191847c80af0e3c43a805680430d9c0108061034e04c407c404d809a051c02040eb857e000a034c0f100d103961078110816b0c8c05a401986de0062070c39907250366111811a80b305fc02c409f841621aa043c2bd048101ce043832e803f11a4445400f88d201cc1088833042a03b4039821101de03ac114822501c2007c007816f077215cc2bf855300f3)))) (q (q (ReplayFast.packedGroup 6 0x29c1ff812682070ca40878521007a0c541dc81ff0406214c34940ad841e0482052c19d015a029207bc1d109290346113817c811702ac057801a80bf08640ec8195011603da00fc197044a007c0a8820d02a6017a066c1f903e606da065c6030312178202fc415020620d40ab80cb00bd01ae43f850307d2025c42e80cd01a20bac15c829b053a006c0e2819104a201ac1d582928263085c42b407b8b7201ec2f64127864e049a04cc0b1013104be17a81f081d711b4075412d802a0132095c20302ed049e18a823c824b0c5c3044101839608d207bc203099d03b618b841c81bf0c5c08740c7818e009204ec469064214ca015c54510d20bca007c00f113500660618006802b00ac00c84950042212c24b81bd018609dc0bc8101023a005420f817f08ee22540e2852880bb022404e805d01be06f406e40d7824a1952064c3170c6502f618c864e80ff0c54322407d829e03b2019c32105360a7409e814705b9006601980190d6a21d415c402b818603dc061802b057101d60b7807c806701d414b80c30056124424a8497079a14c4191833f0dd600cc06482f3091205e2019c29704e6049c03f82ad037e00ca015c0d705e6035c05e82730d6a00ac093c2af00f9035e221845d025d00ae03f82970056124c1e68531106e0a3c0b640c98a620cfc42683cd00fe20dc12b813f084e0fe41764075857209b403a80c904be11541794075857209b40938495092e0844061824105e60c2c18782c3058a114424481a1090e0ad40a980d9003e071423e807506d604fc06b41278572030c07bc76d01ee110c249403184221044018412585f619ba07bc21104da10f412082f30616117422380d908f901f607b807d00350466100803881af0bbc15c82c501ad01ce0ec807281ef03dc00d4113882a14c204ec09d0665043610d82210d35041e1d183a70235001e1148006820b1ad443a40f782820a62073c26d08e9035e0078292809b013433a4057845a11a4006800300fe01f416081b502f1013633b81050096191c02685f701ee19f4194821b113a134418a80e709ae19a419a88a1090a10a41ea8679009611a4209809710fe120423184b9049a015a026c211009a035c19183cd092a214c0e8867d020e224418a8668820f080431140d781ce19f444887b504020f543118481020e19e2026c04d0a62125420a86230402035a083c14f0422105408e86a5037206dc07d81f50332056c0c3833702d6147c0e8405980b2061a082c679091e012a07bc20301af19f406b860c81e310ec0d640e984060c5c03d83bf01e2220c18182a109ea128c26380e881e3080c283850f0986128c074c0e903d21342074c07b077e0582073c3170cb9013632e8317009903661e583c70235035e194803c8097012c33d409984aa0b7a025c6750096191c01b867c8097191c04c85c701ae10d402540d7823e0262054c0c10736111442240998cea191c04c80a904321832054c205046a136429e8677084a17da04cc0990c8d027e01682de81330c64026860d0cee11ac116821904fe03bc07883ff0772197414b80990c46100c334831f00060b0401682ad05be01fc042402d88d6000c16080eb045a00b204cc22d031e047407d850d03720664042c0d502f1005e1068197018208944408153037a005a026c677009a19f2038c0fb029211840dc406588be0ea4027c1c90a51011e0608046809b19d4087860c8097197408c85f68093052c04f4043862e2272020c517025900fe10485ce801b0c8c2988297079a0c441fc84e10a560ddc257800d058d00f610d82390a4500ee16b85308073086442b403783a61e1a019c0330a51006615e801880670acc43b4031879611f2016c25304aa072400e8179070e14a2015c443046221da012c27305dd00861168084803b000c160816e803309b444b4017832e0de40ab805e800f056c0714005862e1e4a000c1cd07460e941c6839107160e3c19e837d08c200f411f802d0002001400387b30fe21d6c3f680e907ea00ac3ee8017006608ba00bc01706ea0dec0d187eb05920d7c1d9833a800f118400283a3074a0e341c8838b071e0cf400c87cf0fa61d441fa849d03521efc00e803706ea0dec39087cd059200941af83b3080e1494296813b093e001c054401d8f0a04c401986e880331184002838d07160df40928019045e1ea43a281e1093a07043cd804d0e6205d401f40198256118400283a5071a006438d86c9093a0704381801d01ed006623083a3074a0e441c58018800b0e341c887d10fde2074092812b03821e9c0108718800300b401e823f08c207341d1838d07220e2c1c7833d06fa001401880010f721fdc02582e5107613ac277883d09fe00e43ca8233013200cc3ef40398096214416482cd06f61f7a000c005005a11840e683a3074a0e341c8838b00021f64092812b0f5a1c7400cc065003100060e68461005a0014018803d07460e341c8838b071e0df41728039000206e43c58131034a1bbc41286a880030b9401883a3072200ec0ed800105920b341bd87c280770e941c8837d01ee0bf43e1801d802e007416a403985ca012c09281c10a72214417e84ef09e60b2427f83810672044c1ec87ab06f62032018c38d07221d843a9876b024a04ac0e087470d96008607b8019052200760b386a4800b00b401e8461039a0e8c1d2838d0722) (ReplayFast.packedGroup 6 0xaf417784a9072e009427d8033026e10a42e0841d021a112c32640438c02000c00c801d009a0af406182ef09520e5c012803309f6174434786171062199a019c2bd00660272007c0c1110202940478095028e003a010c0590c7500760108003003a012433085fb0086192a024c0030042007419380070092220c06f85050a12143c19a84ab094601744408185011201ec04d40498be6187c321820700b200f431981850c11008600381150ba216ec08885be803b1944300868b01d2199a001c4950032124c07584690826000c04c801d0092038c0f781f7016a214c01083c505560b7c08d829901b6051c13a888f02ba016a024c4690826026400e80d5036a0b7c01081f3054a0a62010c2a310a5006600c8645003219bc024827b00420064024804d064e0034100860b0432215c2478134804313ec00c804d064e19bc00c80490bea19b42e5848f0ce10066028804901560144024827b0bfa0154006804900a20084044806504f6022c343833301d2006406b408b8402143c25181090c2501962db85b904321be426b84c902f60f5407c85cc80ab13ec028c0510092001c30d804d025e141c29e84b500aa193a028c04d025e143c25185070a7a0124028800d096a08040848615091e184a028c04d025e143c25185070a7a019425a826b0092078c0c2863d091e0142032c04d025e143c25180070bde134410b81850c31012602480070c4217d433982070652019432284fb0c1600f433640658092191402486690ce60ca42fa80070c42086c02c84d10c6a135c19a81850c16148c33640498092019418a86070ca2017e087864a8093019400682010116017c4408089046a135c26c84c900920c1418383290c0204ac30b405f80ca00340248305060e0ca4300863f00be185a024c065001a022c10080488117086410d861680cb019427d804c80cb001c09785050a1e0cd4251818500bb0194034805d01031944272862e80d318b4272861880bb09ac36e863e80b3139411b826a80a3076431d40078346001c0064041820e118a00cc2b70cc5001e00c8007012e02b4114887701aa06e40668191045604e40a1818701e2118a00cc0070032025c26a4019800e125c10780510032016443b80d50322010429483e507be051405981b9033602ea020c87701aa083c1a0834f00ba010407e80910289010605f80b9045206d40708155008101761078229090601a40594059811a024c045889a80a3065c06080c510ee226c046808a8033030c02e8018800f001c249401984ee0062003c495082a001c114819101fa025c43f8481036a0144115815500ee066c06780590015001e0618277000e02bc04081b8815b1064205845d015902ee07f81ac816708a41f08145036d02b60d685288123045c40f407188d613e202ec0af01b9011e18a860a801b011c0068606808f011c006861a808f0634006804701210156247864c808f011c059864d0836113a023c64d0156013402382f50c89011e2df805d008e015443b84d501aa01c40c740ab84f61932048c00d0121029e210882902d60f42048c65109260484325406f82461a1a011c62305f21872009c323079a03da006c0130c2600340098628801b003400985cc801b01bc011801308d200540068219015602442ff812d064e215c19881e703ca143c33784a305ea0aec1b18295014e02ec2f3887d0c75029e11680fb014e06640fd8479023a02140dc4091825a02440cb80bb014e19ba055c0e5084204b419380790662143c31d84a310fa090c2f3400d88d20c8c1e68297001a20a442581fb02c902462ff82190d1a03bc31d406f802601bc33185fd01d21a1a03cc3170cc501be00980230daa042426e850100de0ccc15b80d680df1084059809f0929013e18a866e8047004c24b401f88ba013a009c06f025a004c01186030226007c24781250d3e18140778616804704b41938091004603cc108810f00f20c541dc88530c41008e20a8113003e123c08e81210c7e199c441850f094621f42f580fb0046227c05580848123189c10c812d0226007c247868b0cc218e418b80ee80df004c048806f0b7216dc37c84d7066a048c24785d080df024400980ad0c06083c20a848f0bda185c074889d0c120c54030806f0c1502b6056810301e7123c31640ad891e105410782190242180410180e90296134433384d909b60c8c14b8061098612841dc83c9078a02b40af83f3033603cc1ce811b08a6118c22381fa81df10bc20e40918026189c24780ef06260c5c18a81d10cc219b4037c06f08a6024427640ef8bf6227434540658c0213942f84049862a215a009c065002604b402486028027004c032860307a6086408484d7066a048c315831910b60c04026827b0d2d01960c6801700ca081418c812d064e215c01c82170c0901960c6812d002a124c00b80550c2a03bc1938219002e18f442b833103ce0794282850f094621f42f480fb08a619c415d80a70612066c0cc829500ca07ec0a483250b5e019c03a40ef826e049c09a401380261842024c21910b618aa009c013025a086442d8688802701242dd8049002608642ef823501de13741258501092609ec025812f024e1772024c627092604cc08484d909ba130c28085fb0d120124330827b009604bc3368127805a01ba090c10f00f20c4c1dc80f6814f03ec10681b30a1a)) (q (ReplayFast.packedGroup 6 0xa5c19184f90dd6008c005806701ba00d427083cd0319002e061801704f6124c138801d09f6000c2348025052e0c8c375800b01ba018c03a818c804705a401181ef02f1007615e801c804b030c27d80170006005415c8009810e01b41d680e700120adc130401581a60abc2cf400981ba002401581490029001e07a800680470dcc12d81d700c1005609480148003000434140218002192200dc0010cd500660008680802f00042e4401580021792009c0010cfd00460008636801f0004342400d8002183a003c0010cbd001600086248007014c000c00f002e00dc0078043005a000c27285490a0204bc00284930002001c0168013014e196a001c00f002e0004003800d029e00541148003005a18f403e80130c660c5c3da863b07aa025c43f8415031211bc05f811d053a004200bc0170632003c0008007001a053c00a82290006010c018862e802f003c0008007001a053c00a82290006010c016864f0c5e004c10f842f01da190a007c00f009e081418c8001000e00340a780150452000c0218327005a04c431f400f8002001c006814f002a08a40018043064e00b434786510c7e004c02883310a1e128c43e81890bd5000e1068017099a030404186b3039d000600d8001003200dc30d4001803218ac00080190c3600b431680210006010c00a803b0046187c18b85c1085e003c30c4001805a0064316861b0436189c010800d02e20ccc08085050a1207fc1018335094217bc09680690c52032c429800107720e7a010c01b003218840068019005a0ca418a83310a0a0cd4021818500d1006e00c802d0c59006600d804305f20084012802f00320c6415b8028805f010c17c802d0065009601080248053044432040258086009409b83270662141419a8029064e00b401c8080804b00b401f868e804300a4012802f0006010c010805904360ca4023888701920532017c01b004a00a40174031843e03ba017c64d005a000c02182f5010219142a488870a020014321400184220c84209885300620f1c0ab819f08c6036402080010ca5009600d8025005a18fc3288217005a000c021832705ea1a34339888700a20532012c01b005a000c021821105ea0be434686730cb2104c42983cb078e055c017401b803600a40228043064e00b40248319004a0cba024c64f00b218f2022c043064e00b431f868f06320cbc28784a304d6194200dc01b0052010c0168333004b141428783350946015c040401b803600b402180450a0a143c0128335094618fc1358080808b010c193802d065e108c0198050804b000c108802d06421424250868d0826214c018868b07720f1c1f9815705e1006e022801b005a19cc34780250085006e00d80458052010c022804780b218d418a8110808b0ccc282802d066a020200dc04f0036010c1008049064e011410b80728037013c02380030a620034016849508ba21ec06081df108a006a023c5ff008e0ca4197850f0946012c02bc2010439012e02185ff008e0ca41978505066a1394014862e808f17fc0218327065e143c251804f04d600a4022c02d0c7d00a60c2800c803700b42f5400d8052011c022801b000600ec006804b0c2a0c64088404b8036181a022c01b024a0112023c01b008e00340888606808b0ca400d800d0c0e00e610d814c805300b430b801b808a0ca4006801b0632046400d80450632017a00dc003025a0114194800d0036012c100803d0072135c26e83350a0204bc014405581820752014c045005219b2025c01b008a000c025803b017a043c357404b80fe017a00dc045065200340258201007a00e426e85010006006c096404b808a192c06f8642808b003402a831908e2011402583270232013a01fc02d08e2011402583270cce00fc345405580aa00340168003009e015c347803b805a00ea02bc219025a0c9c024814c80ab0034001812d009e0c9c08c8051805a0c5c333404f805a1942024c02d062a19ca01cc201021100a6001806f110e1a2200dc01b005100b6001811f001a013c001812d00a2047c1008327005a00e4308402d800604b402a802500a2047c024848f04020c9c02b801f0059015e01c860a80ab0144001811f0092123c100812d064e00e430a40518092123c09a801f026d013e001812d009e009419380490c96191401f801f0c85013e024848f0c9d0126001804f092e0124001864d0402011402680790052143c251810900a1013e3268003008a01341938201009e00a401c850f094601460f181df0c2606242f34049802a015a022c0150005010e096800280670adc32c402f833e0102016c0390c2a00fc3044025808a04ba00ec0c70065006e18b866080330adc32b400b814202da001c01d000e0064001818d00d6140c1f480970902061443f800b014602fc05c8077003600941a7849705720c8412782df05b604f4137888e804b08b4235848f004a10ec220821305be09640b9402588ba0604294401d8032041400c8003003a125c00fc0eb004a105c00f4025863e01c4160822d013e0264042401d80060064003831f00e20b0414b802d045a0094294801d10ee05e405882df06e220dc017889a803b0094294848f063e01c41608435045a11ac06080bf070e0074047847b028e027a012c3e307ba0ac409e887701aa027a00ec34f03420562001c0030086007400c804d0186) (q (ReplayFast.packedGroup 2 0x600280110326022401080190152123c22280d100aa003400a8000800b008400b8003000a09ac26c853d0032004c01081d9042e123c0008007004e007c00d401d800a01640084007800e000200ac3d50215002e00282010041002600c84fb031e030c138801704f6124c00e801508d2000c27d8009004a) (ReplayFast.packedGroup 0 0x1001e005c001800b00420024026832b003a004c01e81850019)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13446 : (runProg 6 (evenMask 217) (s13446,get4 s13446 0) p13446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h88 h92 h103 h104 h108 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u104 (R u88 (R u80 Z399 80) 88) 104)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u104 (R u80 Z2481 80) 104) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u128 (R u104 (R u88 Z2886 88) 104) 128)
  have u79 := (R (R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96) u112 112)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s13446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7739,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u29 Z1501 29),Z2952,(R (R Z5101 u14 14) u78 78)⟩,⟨(R (R Z295 u72 72) u78 78),Z1826,(R Z3233 u64 64),(R (R (R (R Z5184 u14 14) u60 60) u78 78) u112 112)⟩,⟨Z926,(R u45 Z2297 45),Z3735,Z6839⟩,⟨(R u88 Z1181 88),(R u49 Z2579 49),(R (R Z4188 u14 14) u78 78),Z7491⟩⟩,⟨⟨(R u1 Z38 1),(R u29 Z1568 29),Z2991,(R (R Z5120 u14 14) u78 78)⟩,⟨(R u65 Z441 65),(R Z1948 u40 40),Z3335,Z5544⟩,⟨Z988,(R u109 Z2361 109),Z3829,(R Z6964 u108 108)⟩,⟨Z1304,(R Z2650 u60 60),(R Z4656 u112 112),Z7537⟩⟩,⟨⟨(R u1 Z91 1),(R u113 (R u65 Z1695 65) 113),Z3030,(R (R (R Z5138 u14 14) u78 78) u96 96)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u109 Z2116 109),Z3506,Z6751⟩,⟨(R u88 Z1027 88),(R u113 Z2508 113),Z3877,Z7205⟩,⟨Z1369,Z2754,(R (R (R Z4758 u14 14) u72 72) u78 78),Z7593⟩⟩,⟨⟨(R Z165 u12 12),Z1763,(R u128 Z3089 128),(R (R (R Z5161 u14 14) u78 78) u120 120)⟩,⟨(R u80 (R u79 Z758 79) 80),(R Z2188 u108 108),Z3620,Z6804⟩,⟨(R Z1119 u24 24),(R u49 Z2528 49),(R (R Z4152 u14 14) u78 78),(R Z7245 u92 92)⟩,⟨(R (R Z1437 u12 12) u60 60),(R u103 Z2829 103),(R (R Z5075 u14 14) u78 78),(R Z7695 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7751 u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u29 Z1507 29),Z2975,(R (R Z5106 u14 14) u78 78)⟩,⟨Z300,Z1833,(R u128 Z3244 128),(R (R (R Z5188 u14 14) u78 78) u120 120)⟩,⟨Z933,(R u45 Z2312 45),Z3761,Z6846⟩,⟨(R u88 Z1228 88),(R u49 Z2591 49),Z4418,Z7497⟩⟩,⟨⟨(R u1 Z43 1),(R u93 (R u79 Z1593 79) 93),Z2999,(R (R (R Z5124 u14 14) u60 60) u78 78)⟩,⟨(R Z483 u12 12),(R u104 Z1965 104),Z3385,Z5611⟩,⟨Z993,(R u45 Z2385 45),Z3847,Z6992⟩,⟨Z1323,Z2669,(R Z4680 u120 120),(R Z7550 u108 108)⟩⟩,⟨⟨(R u1 Z103 1),Z1736,Z3034,(R (R (R (R Z5143 u14 14) u78 78) u96 96) u112 112)⟩,⟨(R u76 Z548 76),Z2136,Z3536,(R Z6757 u108 108)⟩,⟨(R Z1039 u92 92),(R u113 Z2512 113),Z3885,Z7213⟩,⟨Z1382,Z2777,(R (R (R (R Z4763 u14 14) u72 72) u78 78) u112 112),Z7603⟩⟩,⟨⟨(R u76 Z182 76),Z1789,(R u109 (R u93 Z3141 93) 109),(R (R Z5172 u14 14) u78 78)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2209,Z3642,(R Z6811 u108 108)⟩,⟨(R u88 Z1133 88),(R u49 Z2532 49),(R (R Z4164 u14 14) u78 78),(R Z7258 u108 108)⟩,⟨(R u29 Z1474 29),(R u103 Z2833 103),(R (R Z5086 u14 14) u78 78),(R (R Z7712 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7779 u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1535 93),Z2983,(R (R (R Z5111 u14 14) u78 78) u120 120)⟩,⟨(R u103 Z342 103),Z1860,(R u128 (R (R Z3313 u96 96) u112 112) 128),(R Z5432 u96 96)⟩,⟨Z960,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3765,Z6853⟩,⟨(R (R (R u88 (R Z1253 u72 72) 88) u96 96) u120 120),(R u113 Z2605 113),Z4510,(R (R Z7515 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1628 u24 24) u64 64),(R Z3020 u60 60),(R (R Z5128 u14 14) u78 78)⟩,⟨(R u76 Z500 76),(R u104 (R u103 Z2013 103) 104),Z3420,Z5773⟩,⟨Z1003,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3854,(R Z7088 u108 108)⟩,⟨Z1350,(R Z2677 u120 120),(R Z4704 u112 112),(R Z7579 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),Z1754,Z3042,(R (R (R Z5147 u14 14) u78 78) u96 96)⟩,⟨(R u79 Z556 79),Z2156,Z3589,(R Z6772 u108 108)⟩,⟨(R u93 Z1076 93),(R u113 Z2516 113),(R (R Z4130 u14 14) u78 78),(R Z7220 u108 108)⟩,⟨(R Z1408 u92 92),(R Z2784 u120 120),(R (R (R Z4767 u14 14) u72 72) u78 78),(R Z7615 u108 108)⟩⟩,⟨⟨(R u1 Z195 1),(R u103 Z1808 103),Z3158,(R (R Z5176 u14 14) u78 78)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z2238 u108 108) u111 111),Z3649,Z6816⟩,⟨Z1148,(R u113 Z2553 113),(R (R (R Z4172 u14 14) u78 78) u112 112),(R Z7325 u108 108)⟩,⟨(R u93 Z1485 93),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z5090 u14 14) u78 78),(R (R Z7716 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7820 u108 108),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u29 Z1555 29),Z2987,(R (R Z5115 u14 14) u78 78)⟩,⟨Z354,(R u109 Z1906 109),Z3318,Z5511⟩,⟨Z979,(R u45 Z2332 45),Z3813,(R Z6866 u108 108)⟩,⟨(R u93 Z1286 93),(R u113 Z2616 113),(R (R Z4540 u96 96) u120 120),Z7522⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z3024 u60 60),(R (R (R Z5134 u14 14) u78 78) u120 120)⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R (R u104 (R Z2082 u72 72) 104) u112 112) u120 120),Z3493,Z6536⟩,⟨(R u88 Z1016 88),(R u49 Z2496 49),Z3866,(R Z7126 u92 92)⟩,⟨(R Z1357 u92 92),Z2734,(R (R (R Z4754 u14 14) u72 72) u78 78),(R Z7585 u92 92)⟩⟩,⟨⟨(R u65 Z130 65),Z1758,Z3049,(R (R Z5156 u14 14) u78 78)⟩,⟨(R u80 (R u76 Z596 76) 80),(R Z2183 u108 108),Z3615,Z6797⟩,⟨Z1091,(R u113 Z2521 113),(R (R Z4142 u14 14) u78 78),(R Z7239 u92 92)⟩,⟨Z1414,Z2796,(R (R Z4872 u72 72) u120 120),Z7630⟩⟩,⟨⟨Z247,Z1818,(R u128 Z3196 128),(R (R (R Z5180 u14 14) u60 60) u78 78)⟩,⟨Z907,Z2247,Z3726,(R Z6833 u92 92)⟩,⟨(R Z1170 u24 24),(R u113 Z2557 113),(R (R (R Z4180 u14 14) u60 60) u78 78),(R Z7355 u108 108)⟩,⟨(R u93 Z1493 93),(R u113 Z2927 113),(R (R (R Z5097 u14 14) u78 78) u112 112),(R Z7734 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7748 u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u29 Z1502 29),Z2965,(R (R Z5102 u14 14) u78 78)⟩,⟨(R Z296 u72 72),Z1827,(R Z3234 u64 64),(R (R (R Z5185 u14 14) u78 78) u112 112)⟩,⟨Z927,(R u45 Z2303 45),Z3756,(R Z6841 u108 108)⟩,⟨(R u88 Z1182 88),(R u49 Z2587 49),(R Z4350 u112 112),Z7492⟩⟩,⟨⟨(R u1 Z39 1),(R u93 Z1590 93),Z2993,(R (R Z5121 u14 14) u78 78)⟩,⟨(R u65 Z446 65),(R u104 Z1962 104),Z3339,(R Z5598 u96 96)⟩,⟨Z989,(R u109 Z2363 109),Z3830,Z6969⟩,⟨Z1307,Z2662,Z4672,(R Z7546 u108 108)⟩⟩,⟨⟨(R u1 Z92 1),(R u113 (R u65 Z1701 65) 113),Z3031,(R (R (R Z5139 u14 14) u78 78) u96 96)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u109 Z2121 109),Z3528,(R Z6753 u92 92)⟩,⟨(R u88 Z1028 88),(R u113 Z2509 113),Z3879,Z7206⟩,⟨Z1370,Z2759,(R (R (R Z4759 u14 14) u72 72) u78 78),Z7594⟩⟩,⟨⟨(R u76 Z175 76),Z1773,(R (R Z3102 u92 92) u108 108),(R (R (R Z5162 u14 14) u60 60) u78 78)⟩,⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z2189,Z3633,(R Z6807 u92 92)⟩,⟨(R u88 Z1122 88),(R u49 Z2529 49),(R (R Z4154 u14 14) u78 78),(R Z7246 u92 92)⟩,⟨(R u29 Z1468 29),(R u103 Z2830 103),(R (R Z5078 u14 14) u78 78),(R (R Z7698 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7752 u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u29 Z1509 29),Z2976,(R (R Z5108 u14 14) u78 78)⟩,⟨(R Z323 u39 39),Z1834,(R u128 Z3246 128),(R (R (R Z5189 u14 14) u78 78) u120 120)⟩,⟨Z936,(R u109 Z2314 109),Z3762,(R Z6849 u108 108)⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),(R u113 Z2602 113),(R Z4450 u112 112),Z7498⟩⟩,⟨⟨(R u1 Z44 1),(R u93 Z1594 93),Z3012,(R (R Z5125 u14 14) u78 78)⟩,⟨(R u76 Z488 76),(R u104 Z1966 104),Z3395,(R Z5710 u96 96)⟩,⟨Z997,(R u45 Z2394 45),Z3848,(R Z6994 u108 108)⟩,⟨Z1327,Z2670,Z4688,Z7561⟩⟩,⟨⟨(R u1 Z104 1),Z1737,Z3035,(R (R (R (R Z5144 u14 14) u78 78) u96 96) u120 120)⟩,⟨(R u79 Z550 79),Z2150,Z3564,Z6761⟩,⟨(R u29 Z1044 29),(R u113 Z2513 113),(R Z3955 u112 112),(R Z7216 u92 92)⟩,⟨Z1402,Z2778,(R (R (R (R Z4764 u14 14) u72 72) u78 78) u120 120),(R Z7612 u108 108)⟩⟩,⟨⟨Z183,(R Z1791 u39 39),(R u109 (R u93 Z3147 93) 109),(R (R (R Z5173 u14 14) u78 78) u112 112)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2235,Z3644,Z6812⟩,⟨(R u88 Z1134 88),(R u113 Z2550 113),(R (R Z4166 u14 14) u78 78),Z7290⟩,⟨(R u29 Z1477 29),(R Z2835 u120 120),(R (R Z5087 u14 14) u78 78),(R (R Z7713 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7780 u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1552 u78 78) u96 96),Z2984,(R (R (R Z5112 u14 14) u60 60) u78 78)⟩,⟨(R u79 Z343 79),(R Z1868 u108 108),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),Z5436⟩,⟨Z962,Z2329,Z3767,Z6854⟩,⟨Z1254,(R u113 Z2612 113),(R Z4514 u96 96),(R Z7516 u92 92)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1629 u16 16) u64 64),(R Z3021 u60 60),(R (R Z5129 u14 14) u78 78)⟩,⟨(R u76 Z501 76),(R u103 Z2022 103),Z3488,Z5992⟩,⟨Z1004,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3855,(R Z7096 u92 92)⟩,⟨(R Z1354 u92 92),(R u49 Z2682 49),(R Z4706 u112 112),(R (R Z7581 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z126 65),Z1755,Z3043,(R (R (R Z5153 u14 14) u78 78) u120 120)⟩,⟨(R u79 Z557 79),Z2159,Z3591,Z6793⟩,⟨(R u93 Z1077 93),(R u113 Z2517 113),(R (R Z4134 u14 14) u78 78),Z7224⟩,⟨(R Z1409 u92 92),(R Z2786 u120 120),(R Z4804 u72 72),(R Z7616 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),(R u103 Z1809 103),(R Z3181 u64 64),(R (R Z5177 u14 14) u78 78)⟩,⟨Z883,(R (R Z2240 u108 108) u111 111),Z3651,(R Z6829 u92 92)⟩,⟨Z1161,(R u113 Z2554 113),(R (R (R Z4174 u14 14) u78 78) u120 120),(R Z7343 u92 92)⟩,⟨(R u93 Z1486 93),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z5093 u14 14) u78 78),(R Z7727 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7821 u108 108),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u29 Z1557 29),Z2988,(R (R (R Z5116 u14 14) u78 78) u96 96)⟩,⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R u109 (R u103 Z1911 103) 109),Z3324,(R Z5521 u96 96)⟩,⟨Z980,(R u45 Z2335 45),Z3823,(R Z6867 u108 108)⟩,⟨(R u93 Z1287 93),(R u113 Z2617 113),Z4600,(R Z7524 u108 108)⟩⟩,⟨⟨(R u65 Z70 65),Z1659,Z3026,(R (R (R Z5135 u14 14) u60 60) u78 78)⟩,⟨(R u76 Z541 76),(R u45 Z2084 45),Z3495,(R Z6544 u108 108)⟩,⟨Z1019,(R u49 Z2505 49),Z3868,(R Z7130 u108 108)⟩,⟨(R Z1359 u92 92),Z2748,(R (R (R Z4755 u14 14) u72 72) u78 78),(R Z7586 u92 92)⟩⟩,⟨⟨Z139,Z1760,Z3051,(R (R Z5158 u14 14) u78 78)⟩,⟨(R u80 (R u76 Z602 76) 80),(R Z2184 u108 108),Z3617,(R Z6799 u108 108)⟩,⟨Z1095,(R u49 Z2523 49),(R (R Z4144 u14 14) u78 78),(R (R Z7241 u92 92) u108 108)⟩,⟨Z1415,(R Z2810 u39 39),(R Z4874 u72 72),(R Z7688 u92 92)⟩⟩,⟨⟨Z263,Z1820,(R u128 Z3197 128),(R (R Z5181 u14 14) u78 78)⟩,⟨Z920,Z2253,Z3729,(R Z6835 u92 92)⟩,⟨(R Z1172 u24 24),(R u113 Z2558 113),(R (R Z4182 u14 14) u78 78),(R Z7363 u108 108)⟩,⟨(R u93 Z1495 93),(R u113 Z2934 113),(R (R (R Z5098 u14 14) u78 78) u120 120),Z7735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z7749 u108 108),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u29 Z1504 29),(R Z2967 u60 60),(R (R Z5103 u14 14) u78 78)⟩,⟨(R (R Z297 u72 72) u78 78),Z1828,(R Z3235 u64 64),(R (R (R Z5186 u14 14) u78 78) u112 112)⟩,⟨Z931,(R u45 Z2304 45),Z3758,Z6842⟩,⟨Z1193,(R u49 Z2589 49),(R Z4402 u112 112),(R Z7494 u108 108)⟩⟩,⟨⟨(R u1 Z40 1),(R u93 (R u79 Z1591 79) 93),Z2994,(R (R (R Z5122 u14 14) u78 78) u112 112)⟩,⟨(R Z455 u77 77),(R u104 Z1963 104),Z3351,(R Z5606 u96 96)⟩,⟨Z991,(R (R Z2381 u78 78) u112 112),Z3842,(R (R Z6985 u92 92) u108 108)⟩,⟨Z1321,Z2663,(R Z4674 u112 112),(R Z7548 u108 108)⟩⟩,⟨⟨(R u1 Z101 1),(R u113 (R u65 Z1704 65) 113),Z3032,(R (R (R Z5141 u14 14) u78 78) u96 96)⟩,⟨(R u76 Z546 76),(R u109 Z2122 109),Z3531,Z6754⟩,⟨Z1031,(R u113 Z2510 113),Z3880,(R Z7208 u108 108)⟩,⟨Z1375,Z2768,(R (R (R Z4761 u14 14) u72 72) u78 78),(R Z7598 u108 108)⟩⟩,⟨⟨(R u76 Z176 76),Z1774,(R u45 (R u29 Z3115 29) 45),(R (R Z5163 u14 14) u78 78)⟩,⟨Z830,Z2197,Z3637,Z6808⟩,⟨(R u88 Z1124 88),(R u49 Z2530 49),(R (R Z4156 u14 14) u78 78),(R Z7250 u108 108)⟩,⟨(R u29 Z1471 29),Z2831,(R (R (R Z5083 u14 14) u78 78) u112 112),(R Z7702 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7763,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1531 93),Z2978,(R (R Z5109 u14 14) u78 78)⟩,⟨(R u79 Z340 79),Z1838,(R Z3263 u111 111),(R (R (R Z5191 u14 14) u60 60) u78 78)⟩,⟨Z941,(R u109 Z2315 109),Z3763,Z6850⟩,⟨(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120),(R u113 Z2603 113),(R Z4494 u112 112),Z7499⟩⟩,⟨⟨(R u1 Z45 1),(R u93 (R u79 Z1595 79) 93),Z3017,(R (R Z5126 u14 14) u78 78)⟩,⟨(R u76 Z489 76),Z1975,Z3399,(R Z5711 u96 96)⟩,⟨Z998,(R (R Z2457 u16 16) u40 40),Z3849,(R Z7002 u108 108)⟩,⟨Z1330,Z2674,(R (R Z4694 u112 112) u120 120),Z7564⟩⟩,⟨⟨(R u65 Z115 65),Z1749,Z3037,(R (R (R (R Z5145 u14 14) u60 60) u78 78) u96 96)⟩,⟨(R u79 Z551 79),Z2151,Z3572,Z6762⟩,⟨(R u29 Z1057 29),(R u113 Z2514 113),(R (R (R Z3978 u14 14) u72 72) u78 78),Z7217⟩,⟨Z1406,Z2780,(R (R (R (R Z4765 u14 14) u60 60) u72 72) u78 78),(R Z7613 u108 108)⟩⟩,⟨⟨(R u76 Z187 76),(R u103 Z1796 103),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5174 u14 14) u78 78) u120 120)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z2236 u108 108) u111 111),Z3645,Z6814⟩,⟨(R u88 Z1135 88),(R u113 Z2551 113),(R (R Z4168 u14 14) u78 78),(R Z7309 u92 92)⟩,⟨(R u29 Z1483 29),Z2841,(R (R Z5088 u14 14) u78 78),(R (R Z7714 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7818 u108 108),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1553,Z2985,(R (R Z5113 u14 14) u78 78)⟩,⟨(R u103 (R u79 Z344 79) 103),Z1871,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),Z5441⟩,⟨Z967,(R u45 Z2330 45),Z3771,(R Z6863 u108 108)⟩,⟨(R u29 Z1255 29),(R u113 Z2614 113),(R Z4526 u96 96),(R Z7519 u92 92)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z3022 u60 60),(R (R Z5131 u14 14) u78 78)⟩,⟨Z505,(R (R u103 Z2029 103) u111 111),Z3489,Z5996⟩,⟨Z1005,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3856,Z7105⟩,⟨(R Z1355 u92 92),(R u113 Z2708 113),(R (R (R Z4752 u14 14) u72 72) u78 78),(R Z7582 u92 92)⟩⟩,⟨⟨(R u65 Z128 65),Z1756,Z3044,(R (R (R Z5154 u14 14) u60 60) u78 78)⟩,⟨(R u80 (R u76 Z592 76) 80),Z2170,Z3613,(R Z6795 u92 92)⟩,⟨(R u93 Z1082 93),(R u113 Z2518 113),(R (R Z4138 u14 14) u78 78),Z7225⟩,⟨(R Z1410 u92 92),Z2787,(R (R Z4809 u72 72) u120 120),Z7627⟩⟩,⟨⟨(R u65 Z232 65),(R u103 Z1810 103),(R Z3182 u64 64),(R (R (R Z5178 u14 14) u78 78) u112 112)⟩,⟨Z905,Z2243,Z3679,(R Z6830 u92 92)⟩,⟨Z1167,(R u113 Z2555 113),(R (R (R Z4176 u14 14) u78 78) u120 120),(R Z7350 u92 92)⟩,⟨(R u93 Z1489 93),(R u49 Z2895 49),(R (R Z5095 u14 14) u78 78),(R Z7728 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7830 u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u29 Z1564 29),Z2989,(R (R Z5117 u14 14) u78 78)⟩,⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R u109 (R u103 Z1912 103) 109),Z3326,(R Z5527 u112 112)⟩,⟨Z985,(R u45 Z2337 45),Z3825,Z6881⟩,⟨(R u93 Z1292 93),Z2628,(R Z4604 u112 112),(R Z7532 u108 108)⟩⟩,⟨⟨(R u65 Z71 65),(R u49 (R u1 Z1669 1) 49),Z3028,(R (R Z5136 u14 14) u78 78)⟩,⟨(R u76 Z542 76),(R u109 Z2110 109),Z3498,(R Z6576 u108 108)⟩,⟨(R u88 Z1021 88),(R u113 Z2506 113),Z3874,Z7202⟩,⟨Z1360,Z2749,(R (R (R Z4756 u14 14) u72 72) u78 78),Z7588⟩⟩,⟨⟨Z141,Z1761,(R u128 Z3079 128),(R (R Z5159 u14 14) u78 78)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z2185 u108 108),Z3618,Z6800⟩,⟨Z1114,(R u49 Z2526 49),(R (R (R Z4146 u14 14) u78 78) u96 96),(R Z7243 u92 92)⟩,⟨Z1418,(R u103 Z2827 103),(R (R Z4885 u72 72) u120 120),(R (R Z7690 u92 92) u108 108)⟩⟩,⟨⟨Z283,Z1821,Z3209,(R (R Z5182 u14 14) u78 78)⟩,⟨Z923,(R (R Z2266 u12 12) u60 60),Z3730,(R Z6836 u92 92)⟩,⟨(R Z1173 u24 24),Z2575,(R (R Z4184 u14 14) u78 78),(R Z7377 u108 108)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z2942,(R (R (R Z5099 u14 14) u60 60) u78 78),Z7736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7750 u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u29 Z1505 29),(R Z2970 u60 60),(R (R (R Z5104 u14 14) u78 78) u96 96)⟩,⟨(R (R Z299 u72 72) u78 78),Z1832,(R u128 Z3242 128),(R (R (R (R Z5187 u14 14) u60 60) u78 78) u120 120)⟩,⟨Z932,(R u45 Z2305 45),Z3759,Z6845⟩,⟨Z1200,(R u49 Z2590 49),(R Z4404 u112 112),Z7495⟩⟩,⟨⟨(R u1 Z41 1),(R u93 Z1592 93),Z2996,(R (R (R Z5123 u14 14) u78 78) u120 120)⟩,⟨Z459,(R u104 Z1964 104),Z3352,Z5610⟩,⟨Z992,(R u45 Z2383 45),Z3843,(R Z6990 u92 92)⟩,⟨Z1322,Z2668,(R Z4676 u112 112),(R Z7549 u108 108)⟩⟩,⟨⟨(R u1 Z102 1),(R u113 (R u65 Z1705 65) 113),Z3033,(R (R (R Z5142 u14 14) u78 78) u96 96)⟩,⟨(R u76 Z547 76),Z2133,Z3534,Z6755⟩,⟨(R u88 Z1034 88),(R u113 Z2511 113),Z3881,Z7212⟩,⟨Z1380,Z2769,(R (R (R Z4762 u14 14) u72 72) u78 78),Z7602⟩⟩,⟨⟨(R u76 Z181 76),(R Z1788 u39 39),(R u45 (R u29 Z3121 29) 45),(R (R Z5164 u14 14) u78 78)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2198,Z3639,Z6809⟩,⟨(R u88 Z1132 88),(R u49 Z2531 49),(R (R Z4162 u14 14) u78 78),Z7255⟩,⟨(R u29 Z1472 29),(R u103 Z2832 103),(R (R (R Z5085 u14 14) u60 60) u78 78),(R Z7703 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7776 u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1533 93),Z2979,(R (R (R Z5110 u14 14) u78 78) u112 112)⟩,⟨(R u103 (R u79 Z341 79) 103),Z1848,(R u128 Z3291 128),(R (R Z5192 u14 14) u78 78)⟩,⟨Z959,(R u109 Z2322 109),Z3764,Z6851⟩,⟨(R (R (R u88 (R Z1252 u72 72) 88) u96 96) u120 120),(R u113 Z2604 113),(R Z4500 u120 120),(R Z7513 u92 92)⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1627 u16 16) u24 24),Z3018,(R (R (R Z5127 u14 14) u78 78) u96 96)⟩,⟨(R u76 Z499 76),(R u104 (R u103 Z2010 103) 104),Z3413,(R (R Z5748 u96 96) u120 120)⟩,⟨Z999,(R (R Z2458 u16 16) u64 64),Z3852,(R Z7016 u108 108)⟩,⟨Z1341,(R Z2675 u120 120),(R (R Z4696 u112 112) u120 120),(R Z7578 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),Z1753,Z3038,(R (R (R Z5146 u14 14) u78 78) u96 96)⟩,⟨(R u79 Z555 79),Z2152,Z3581,(R Z6768 u92 92)⟩,⟨(R u93 Z1070 93),(R u113 Z2515 113),(R (R Z4128 u14 14) u78 78),Z7218⟩,⟨(R Z1407 u92 92),(R Z2781 u120 120),(R (R (R Z4766 u14 14) u72 72) u78 78),(R Z7614 u108 108)⟩⟩,⟨⟨(R Z190 u72 72),(R u103 Z1797 103),(R u109 (R u93 Z3151 93) 109),(R (R (R Z5175 u14 14) u60 60) u78 78)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z2237 u108 108) u111 111),Z3647,Z6815⟩,⟨Z1146,(R u113 Z2552 113),(R (R (R Z4170 u14 14) u78 78) u112 112),Z7323⟩,⟨(R u93 Z1484 93),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z5089 u14 14) u78 78),(R (R Z7715 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7819 u108 108),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u29 Z1554 29),Z2986,(R (R Z5114 u14 14) u78 78)⟩,⟨(R u103 (R u79 Z346 79) 103),(R u109 (R u103 Z1899 103) 109),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),Z5442⟩,⟨Z969,(R u45 Z2331 45),Z3794,(R Z6864 u108 108)⟩,⟨(R u93 Z1281 93),(R u113 Z2615 113),(R (R Z4534 u96 96) u112 112),(R Z7520 u92 92)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z3023 u60 60),(R (R (R Z5133 u14 14) u78 78) u112 112)⟩,⟨(R Z510 u78 78),(R u104 (R u103 Z2057 103) 104),Z3491,(R Z6004 u108 108)⟩,⟨Z1009,(R u49 Z2492 49),Z3857,(R (R Z7121 u92 92) u108 108)⟩,⟨(R Z1356 u92 92),Z2731,(R (R (R Z4753 u14 14) u72 72) u78 78),(R Z7584 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),Z1757,Z3046,(R (R Z5155 u14 14) u78 78)⟩,⟨(R u76 Z593 76),Z2179,Z3614,Z6796⟩,⟨(R u93 Z1083 93),(R u113 Z2519 113),(R (R Z4140 u14 14) u78 78),(R Z7238 u92 92)⟩,⟨(R Z1411 u92 92),Z2789,(R Z4811 u72 72),Z7628⟩⟩,⟨⟨(R Z244 u77 77),Z1815,(R u128 Z3195 128),(R (R (R Z5179 u14 14) u78 78) u120 120)⟩,⟨Z906,Z2244,Z3708,(R (R Z6832 u92 92) u108 108)⟩,⟨(R Z1169 u24 24),(R u113 Z2556 113),(R (R (R Z4178 u14 14) u60 60) u78 78),(R Z7351 u92 92)⟩,⟨(R u93 Z1490 93),(R u113 Z2921 113),(R (R Z5096 u14 14) u78 78),(R Z7730 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u29 Z1566 29),Z2990,(R (R Z5118 u14 14) u78 78)⟩,⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z1924,Z3328,Z5531⟩,⟨Z986,(R u109 Z2360 109),Z3826,(R Z6960 u92 92)⟩,⟨(R u93 Z1293 93),Z2647,Z4652,Z7536⟩⟩,⟨⟨(R u1 Z89 1),(R u49 (R u1 Z1675 1) 49),Z3029,(R (R Z5137 u14 14) u78 78)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u109 Z2115 109),Z3500,(R Z6632 u108 108)⟩,⟨(R u88 Z1022 88),(R u113 Z2507 113),Z3875,(R Z7204 u92 92)⟩,⟨Z1368,Z2750,(R (R (R (R Z4757 u14 14) u72 72) u78 78) u96 96),(R Z7590 u108 108)⟩⟩,⟨⟨(R Z163 u12 12),Z1762,(R u128 Z3083 128),(R (R (R Z5160 u14 14) u78 78) u112 112)⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z2186 u108 108),Z3619,Z6803⟩,⟨(R Z1117 u24 24),(R u49 Z2527 49),(R (R (R Z4148 u14 14) u78 78) u96 96),(R Z7244 u92 92)⟩,⟨Z1424,Z2828,(R (R Z4899 u72 72) u120 120),(R Z7694 u92 92)⟩⟩,⟨⟨Z292,Z1822,Z3211,(R (R (R (R Z5183 u14 14) u78 78) u112 112) u120 120)⟩,⟨Z924,(R (R Z2268 u12 12) u60 60),Z3733,(R Z6837 u92 92)⟩,⟨(R u88 Z1180 88),(R u49 Z2578 49),(R (R Z4186 u14 14) u78 78),(R Z7490 u92 92)⟩,⟨Z1500,Z2946,(R (R Z5100 u14 14) u78 78),Z7738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13446 ok13446)
