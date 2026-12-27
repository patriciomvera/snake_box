import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s26375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107215270035502) (lf 57349) (lf 57349)) (node (lf 11142328850567594852366) (lf 139650057699454) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 118211661586583) (lf 1130531060959739942) (lf 118211661586583) (lf 118211661586583)) (lf 974953)) (node (node (lf 109960357789828) (lf 1135019269370642508) (lf 109960357789828) (lf 109960357789828)) (node (lf 1007677) (lf 9371846803936382615596) (lf 1007677) (lf 1007677)) (node (lf 17248821465) (lf 972874285662797832) (lf 17248821465) (lf 17248821465)) (lf 3178765)) (node (node (lf 12282159251) (lf 112162266251280) (lf 12282159251) (lf 12282159251)) (node (lf 13758931077) (lf 1080973873812209736) (lf 13758931077) (lf 13758931077)) (node (lf 13282160193960349040712) (lf 8707908128071660404772) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3514795)) (node (node (lf 96218610196615) (lf 9297942725255005323292) (lf 96218610196615) (lf 96218610196615)) (node (lf 130305886822541) (lf 9298122895628379537484) (lf 130305886822541) (lf 130305886822541)) (lf 140203773452463) (lf 878297595318222876))) (node (node (node (lf 872488965) (lf 131954483036272) (lf 872488965) (lf 872488965)) (node (lf 8781505959233624260750) (lf 963880282695057480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794713) (lf 1130512371275055172) (lf 794713) (lf 794713)) (lf 14020088513050675216444)) (node (node (lf 42334217805837) (lf 1144052856904466556) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107757) (lf 100067639148590) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 9003074032256896827400) (lf 1990819) (lf 1990819)) (lf 3309861)) (node (node (lf 1261056275651919880) (lf 123158187999248) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 57730333745223) (lf 1144046258828066928) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772246187) (lf 1044953872617767000) (lf 15772246187) (lf 15772246187)) (lf 3252619)) (node (node (lf 128104447402121) (lf 1135007172125491228) (lf 128104447402121) (lf 128104447402121)) (node (lf 1843401) (lf 1130481580922486792) (lf 1843401) (lf 1843401)) (lf 16175194289) (lf 1008892084880957468))) (node (node (node (lf 13221601413) (lf 109964048269379) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 819750801236148268) (lf 1466419) (lf 1466419)) (node (lf 1728715) (lf 1130531064315183192) (lf 1728715) (lf 1728715)) (lf 141304358953199)) (node (node (lf 25839664226315) (lf 12080971792) (lf 25839664226315) (lf 25839664226315)) (node (lf 1581247) (lf 963875885051199534) (lf 1581247) (lf 1581247)) (node (lf 15638241445) (lf 1153051256375050252) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 1843393) (lf 1135030259721961488) (lf 1843393) (lf 1843393)) (node (lf 14564270277) (lf 1080981570527821910) (lf 14564270277) (lf 14564270277)) (node (lf 139104396091621) (lf 1153049061109858372) (lf 139104396091621) (lf 139104396091621)) (lf 3473791)) (node (node (lf 11745452171) (lf 8265105201110486532124) (lf 11745452171) (lf 11745452171)) (node (lf 16443449555) (lf 1130522263121756172) (lf 16443449555) (lf 16443449555)) (lf 16309182643) (lf 12886278307))) (node (node (node (lf 10134560903) (lf 139650862964862) (lf 10134560903) (lf 10134560903)) (node (lf 9002857884217955877012) (lf 1144013272942362668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980353229) (lf 1130538762775740532) (lf 16980353229) (lf 16980353229)) (lf 9482770506746634698944)) (node (node (lf 12013723795) (lf 1008900880973791248) (lf 12013723795) (lf 12013723795)) (node (lf 614467) (lf 9372080992216517935150) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 972874286602321942) (lf 6912794663) (lf 6912794663)) (lf 3440973)) (node (node (lf 125905692598437) (lf 6420241642551826022428) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980235) (lf 1080976073640771660) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574767) (lf 1153056759033544792) (lf 69826572574767) (lf 69826572574767)) (lf 117653516083216)) (node (node (lf 97318390243469) (lf 1135001675372658732) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098999269854691476) (lf 1130494776001740822) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 69826975162455) (lf 105564660326444)))) (node (node (node (node (lf 1138821) (lf 1135014320159031342) (lf 1138821) (lf 1138821)) (node (lf 105015240155303) (lf 117659959361622) (lf 105015240155303) (lf 105015240155303)) (node (lf 972895731106496662) (lf 1130538757541249062) (lf 972895731106496662) (lf 972895731106496662)) (lf 958553)) (node (node (lf 109962438189188) (lf 1135024762163740739) (lf 109962438189188) (lf 109962438189188)) (node (lf 1564861) (lf 9298077842039919706156) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 7305793433487435923464) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 14429905047) (lf 138550545711120) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821732469624815622) (lf 1008918478797406284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474212521) (lf 1062946280223637542) (lf 128108474212521) (lf 128108474212521)) (lf 3228003)) (node (node (lf 100617059360903) (lf 900818891990171676) (lf 100617059360903) (lf 100617059360903)) (node (lf 1958091) (lf 9371954907919625748556) (lf 1958091) (lf 1958091)) (lf 1974385) (lf 107214598799388))) (node (node (node (lf 1409392645) (lf 139651064430718) (lf 1409392645) (lf 1409392645)) (node (lf 106114751783081) (lf 1144024267790205000) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101272265) (lf 1130537660042870852) (lf 15101272265) (lf 15101272265)) (lf 141304224719069)) (node (node (lf 112711552835723) (lf 98966515712016) (lf 112711552835723) (lf 112711552835723)) (node (lf 12953559197) (lf 963869287981432878) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 1153055654153191432) (lf 7852597349) (lf 7852597349)) (lf 3227943)) (node (node (lf 10478164980977407000588) (lf 918844280247222288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933166948361) (lf 117660630564950) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722662989) (lf 140751985311832) (lf 62129722662989) (lf 62129722662989)) (lf 3219847)) (node (node (lf 128104984289417) (lf 963875883843239964) (lf 128104984289417) (lf 128104984289417)) (node (lf 16175079629) (lf 138000521560072) (lf 16175079629) (lf 16175079629)) (lf 17248952557) (lf 1080971123422527516))) (node (node (node (lf 7231862348606289805445) (lf 112163273834572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388627) (lf 8264925065921484406828) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 1130538760896692312) (lf 1810525) (lf 1810525)) (lf 141304359002353)) (node (node (lf 11745222795) (lf 117659019165712) (lf 11745222795) (lf 11745222795)) (node (lf 17114325175) (lf 1144019870146347054) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 1071953477867782158) (lf 16443547845) (lf 16443547845)) (lf 3293509)) (node (node (lf 319523) (lf 1144052852273938448) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 1135030263614505056) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057627309) (lf 1153055658179723332) (lf 132507057627309) (lf 132507057627309)) (lf 107212852920336)) (node (node (lf 59926403915789) (lf 8855446047466539712540) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443400341) (lf 1130531059349127182) (lf 16443400341) (lf 16443400341)) (lf 139104664576181) (lf 112161460944963))) (node (node (node (lf 11208417415) (lf 963880277192015939) (lf 11208417415) (lf 11208417415)) (node (lf 135801968418967) (lf 1008906383632629804) (lf 135801968418967) (lf 135801968418967)) (node (lf 8523620447) (lf 1152999579059339272) (lf 8523620447) (lf 8523620447)) (lf 3187075)) (node (node (lf 1946329107) (lf 98967723819024) (lf 1946329107) (lf 1946329107)) (node (lf 1663171) (lf 123157517598816) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1153040261929697302) (lf 15638257831) (lf 15638257831)) (lf 3359063)) (node (node (lf 99517413499013) (lf 7527046286976412385308) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551661581) (lf 1080981571198910550) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 1153055660595642472) (lf 16175194347) (lf 16175194347)) (lf 131948912074768)) (node (node (lf 130304812884133) (lf 900815594260594734) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 1130512368188047382) (lf 1761367) (lf 1761367)) (lf 140204310323415) (lf 918828887084392492)))) (node (node (node (node (lf 1138823) (lf 109964250480712) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 109964049055816) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348809) (lf 138003206242392) (lf 53332287348809) (lf 53332287348809)) (lf 1040507)) (node (node (lf 11476770955) (lf 1135030259721961507) (lf 11476770955) (lf 11476770955)) (node (lf 1564851) (lf 9298122878036193493036) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 1153029265873731592) (lf 1925351) (lf 1925351)) (lf 3424537)) (node (node (lf 5972877333) (lf 117659958689808) (lf 5972877333) (lf 5972877333)) (node (lf 15503909063) (lf 1008923976355545174) (lf 15503909063) (lf 15503909063)) (node (lf 8855486620552901755048) (lf 8707908129171172032550) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178861)) (node (node (lf 8486285992611741450374) (lf 1080962877085319196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1958031) (lf 9298239994716249522262) (lf 1958031) (lf 1958031)) (lf 202317723697256) (lf 900805692213452828))) (node (node (node (lf 4630683653) (lf 109964250497096) (lf 4630683653) (lf 4630683653)) (node (lf 132503030833321) (lf 1008923975550238806) (lf 132503030833321) (lf 132503030833321)) (node (lf 761931) (lf 140754334285892) (lf 761931) (lf 761931)) (lf 9445872513899808129212)) (node (node (lf 112711552966797) (lf 918820090991050768) (lf 112711552966797) (lf 112711552966797)) (node (lf 16980091061) (lf 1144013273076580398) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 1062946278478807052) (lf 7315693637) (lf 7315693637)) (lf 3391789)) (node (node (lf 14832345229) (lf 1080976068271767568) (lf 14832345229) (lf 14832345229)) (node (lf 12101532535098123517960) (lf 139650863120510) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 59930162339885) (lf 140753327489132) (lf 59930162339885) (lf 59930162339885)) (lf 3441021)) (node (node (lf 1044928033423917192) (lf 8265042150715703230492) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5839151123) (lf 1130531058946473992) (lf 5839151123) (lf 5839151123)) (lf 141303419314353) (lf 1144000075715076124))) (node (node (node (lf 2617319431) (lf 123158187999299) (lf 2617319431) (lf 2617319431)) (node (lf 99517816152213) (lf 100067639132204) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369933) (lf 1130537662458789992) (lf 8389369933) (lf 8389369933)) (lf 141304358904001)) (node (node (lf 9346855575561) (lf 139649252048912) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953575601) (lf 9371864819434403758126) (lf 12953575601) (lf 12953575601)) (node (lf 1892455) (lf 9076861011850404134926) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 1368227) (lf 100066833694748) (lf 1368227) (lf 1368227)) (node (lf 128107668906121) (lf 1144052856032051324) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127393965) (lf 9076861042636729712710) (lf 139104127393965) (lf 139104127393965)) (lf 13087703056)) (node (node (lf 11068532865973856059404) (lf 9372026939125384740892) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14564237461) (lf 138000521658388) (lf 14564237461) (lf 14564237461)) (lf 16980549813) (lf 131952670957680))) (node (node (node (lf 1122313) (lf 1135017065582231619) (lf 1122313) (lf 1122313)) (node (lf 855784546461073558) (lf 918839888643194924) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585320401457348696) (lf 7305586267904576503816) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326211)) (node (node (lf 12147925139) (lf 963865983540641808) (lf 12147925139) (lf 12147925139)) (node (lf 11953940559313576148996) (lf 112163072409676) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 882802294994272292) (lf 16577781959) (lf 16577781959)) (lf 3391835)) (node (node (lf 8412490009117514285188) (lf 9297933718055750565916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124504285601153036) (lf 1135030264285593696) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507192058031) (lf 1153056760375722092) (lf 132507192058031) (lf 132507192058031)) (lf 138551552344080)) (node (node (lf 8707655931444491223180) (lf 1144009974139043886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151174) (lf 1130538756467507222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1144050111280365782) (lf 1080971124496269356)))) (node (node (node (node (lf 1335435) (lf 117660831875158) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 131954281611376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973401673) (lf 138005085290612) (lf 5973401673) (lf 5973401673)) (lf 2056427)) (node (node (lf 15944059559947) (lf 1144037459110920259) (lf 15944059559947) (lf 15944059559947)) (node (lf 2056371) (lf 9371954890327439704108) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 8560262102494514708488) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 172041) (lf 139650191573008) (lf 172041) (lf 172041)) (node (lf 1646665) (lf 1080987067951743072) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1044942877501489220) (lf 16040960235) (lf 16040960235)) (lf 3408241)) (node (node (lf 92919941079177) (lf 918834390011314204) (lf 92919941079177) (lf 92919941079177)) (node (lf 130855441318030) (lf 9372026976508780085344) (lf 130855441318030) (lf 130855441318030)) (lf 141303419363561) (lf 918841536836894748))) (node (node (node (lf 11074084997) (lf 138551552819324) (lf 11074084997) (lf 11074084997)) (node (lf 1080961229026328744) (lf 1135030262674980960) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 104576584825608356753915930) (lf 1130534361642156102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544902529086)) (node (node (lf 918828892453707914) (lf 1134992876326060048) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1564735) (lf 1008906383766847534) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 140749300662284) (lf 6778560549) (lf 6778560549)) (lf 3408175)) (node (node (lf 1564815) (lf 1080981565829988368) (lf 1564815) (lf 1564815)) (node (lf 15638012103) (lf 1008918478931624012) (lf 15638012103) (lf 15638012103)) (node (lf 132507057873069) (lf 8560181070686570725444) (lf 132507057873069) (lf 132507057873069)) (lf 3359103)) (node (node (lf 3154485291) (lf 8265060165114212745244) (lf 3154485291) (lf 3154485291)) (node (lf 1728659) (lf 1130538755527983112) (lf 1728659) (lf 1728659)) (lf 16577896691) (lf 94569275613228))) (node (node (node (lf 2617434119) (lf 131954483134576) (lf 2617434119) (lf 2617434119)) (node (lf 846776247694688404) (lf 963869287847215148) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16980386013) (lf 1130538762238869612) (lf 16980386013) (lf 16980386013)) (lf 141304224555201)) (node (node (lf 149534722342920) (lf 105564659351568) (lf 149534722342920) (lf 149534722342920)) (node (lf 17248559281) (lf 8855446057362144362542) (lf 17248559281) (lf 17248559281)) (node (lf 7449927751) (lf 8707908119275567382548) (lf 7449927751) (lf 7449927751)) (lf 3162443)) (node (node (lf 10773348923200854310916) (lf 1008898685977493532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5167996939) (lf 1080973874617516104) (lf 5167996939) (lf 5167996939)) (node (lf 9298240007368015970476) (lf 9076861052532334362712) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 13087801360)) (node (node (lf 130304007577771) (lf 900814494748966956) (lf 130304007577771) (lf 130304007577771)) (node (lf 16443482261) (lf 1130531059751780372) (lf 16443482261) (lf 16443482261)) (lf 7986896983) (lf 139649252048931))) (node (node (node (lf 9740205138888510980100) (lf 1008918477656555596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1107989974220062870) (lf 1135012670757371948) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 193520556802136) (lf 7305658325498614562824) (lf 193520556802136) (lf 193520556802136)) (lf 3482023)) (node (node (lf 12147925125) (lf 1144009971319816208) (lf 12147925125) (lf 12147925125)) (node (lf 15369576645) (lf 138551351476348) (lf 15369576645) (lf 15369576645)) (node (lf 1908841) (lf 1107982276363206692) (lf 1908841) (lf 1908841)) (lf 3408225)) (node (node (lf 1324114368627269666) (lf 7527055294175667142684) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 15906480325) (lf 1144052856703139964) (lf 15906480325) (lf 15906480325)) (lf 17114718443) (lf 774708756574732316)) (node (node (lf 1433647) (lf 112162267005004) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 138000521805862) (lf 135804250415303) (lf 135804250415303)) (lf 1144050110474928310) (lf 1144021519279570988))))) (node (node (node (node (node (lf 548871) (lf 963865983540813870) (lf 548871) (lf 548871)) (node (lf 11142328850567594819598) (lf 12886393000) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116164759) (lf 1130533259983028262) (lf 135804116164759) (lf 135804116164759)) (lf 974937)) (node (node (lf 900812293645844612) (lf 1144026463994478659) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 516139) (lf 7896125292435443646508) (lf 516139) (lf 516139)) (node (lf 2105569) (lf 1044931879700856840) (lf 2105569) (lf 2105569)) (lf 3244303)) (node (node (lf 14429642899) (lf 117659824472080) (lf 14429642899) (lf 14429642899)) (node (lf 8412634141899923931268) (lf 1135017069340753992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404841) (lf 9076861023945032040484) (lf 132506789404841) (lf 132506789404841)) (lf 3539297)) (node (node (lf 127005338443943) (lf 9371729701549977747484) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306960629901) (lf 9371909871923351961676) (lf 130306960629901) (lf 130306960629901)) (lf 16040911023) (lf 98966516031516))) (node (node (node (lf 1409359877) (lf 138551552802940) (lf 1409359877) (lf 1409359877)) (node (lf 97318524526761) (lf 1008916278968844360) (lf 97318524526761) (lf 97318524526761)) (node (lf 729161) (lf 1130522266879852612) (lf 729161) (lf 729161)) (lf 14020088513050138345532)) (node (node (lf 81000834017446539126980612) (lf 92369445945360) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8389107741) (lf 105565197287470) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 9076861008551869251592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 237595) (lf 131954281152528) (lf 237595) (lf 237595)) (node (lf 48933166964745) (lf 1144052855897833596) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 1062968271127281752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424633)) (node (node (lf 97318121808009) (lf 1144014371380248604) (lf 97318121808009) (lf 97318121808009)) (node (lf 1974473) (lf 1130484879457419272) (lf 1974473) (lf 1974473)) (lf 141303419347177) (lf 1008913529384468508))) (node (node (node (lf 11074183301) (lf 109964250579016) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 864786797509853228) (lf 12282405043) (lf 12282405043)) (node (lf 2056403) (lf 1130533263338471512) (lf 2056403) (lf 2056403)) (lf 1153061709118619838)) (node (node (lf 25839664226311) (lf 12215189520) (lf 25839664226311) (lf 25839664226311)) (node (lf 17114341567) (lf 1008911881324986414) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 1153056753933271052) (lf 16443613413) (lf 16443613413)) (lf 3547567)) (node (node (lf 15101075613) (lf 1144037459110920208) (lf 15101075613) (lf 15101075613)) (node (lf 15638012101) (lf 1135024766056366166) (lf 15638012101) (lf 15638012101)) (node (lf 132507057823917) (lf 9076861041537218084932) (lf 132507057823917) (lf 132507057823917)) (lf 3506559)) (node (node (lf 15772016811) (lf 8855401011470265925660) (lf 15772016811) (lf 15772016811)) (node (lf 14564352149) (lf 1130531059214909452) (lf 14564352149) (lf 14564352149)) (lf 9224480056519836713138) (lf 13087801512))) (node (node (node (lf 11208302727) (lf 139650862661699) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675319459988) (lf 105565331488812) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14832738461) (lf 140754334679156) (lf 14832738461) (lf 14832738461)) (lf 1157564758318907584)) (node (node (lf 14161207443) (lf 1080958476085461008) (lf 14161207443) (lf 14161207443)) (node (lf 680003) (lf 12886393012) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 140749300744214) (lf 16040927463) (lf 16040927463)) (lf 3457357)) (node (node (lf 99517145063557) (lf 810742501396021276) (lf 99517145063557) (lf 99517145063557)) (node (lf 1925323) (lf 1135019269169315916) (lf 1925323) (lf 1925323)) (node (lf 69826438324271) (lf 8781713156148537688168) (lf 69826438324271) (lf 69826438324271)) (lf 123156241842192)) (node (node (lf 130304007577765) (lf 1144008874627416108) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098997070428668052) (lf 138000521674774) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 140204310421719) (lf 107215270019116)))) (node (node (node (node (lf 1204357) (lf 12886376611) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 123157517500512) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108004270019068054) (lf 140754334040102) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 860249)) (node (node (lf 1006739467) (lf 1135024766928781398) (lf 1006739467) (lf 1006739467)) (node (lf 1548467) (lf 9371864818334892130348) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 7969876220142187741192) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 963870385950048390) (lf 139650057355280) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12027736550504384708614) (lf 1080976072835465292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789159081) (lf 140749300875302) (lf 132506789159081) (lf 132506789159081)) (lf 3342691)) (node (node (lf 127005875364007) (lf 918833290499686428) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663119) (lf 9298239989218691383372) (lf 1663119) (lf 1663119)) (lf 62129856946281) (lf 105564056289308))) (node (node (node (lf 2483134469) (lf 12886392995) (lf 2483134469) (lf 2483134469)) (node (lf 132503030849705) (lf 1008918477992099916) (lf 132503030849705) (lf 132503030849705)) (node (lf 123159866687688) (lf 1130538759554515012) (lf 123159866687688) (lf 123159866687688)) (lf 141304224653533)) (node (node (lf 95118293049477) (lf 100066027339792) (lf 95118293049477) (lf 95118293049477)) (node (lf 16980123837) (lf 1008905284255219758) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 8707610877302113878028) (lf 7047258181) (lf 7047258181)) (lf 3309863)) (node (node (lf 10478164998020038606868) (lf 1008916274136809488) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57729259970569) (lf 123158188703840) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 1071984266475061352) (lf 68727060930637) (lf 68727060930637)) (lf 3375485)) (node (node (lf 792726454291169416) (lf 1080969474155085852) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16175079625) (lf 1130511267736879112) (lf 16175079625) (lf 16175079625)) (lf 141303419347121) (lf 1134996726765027356))) (node (node (node (lf 1105927) (lf 117660630409302) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 8855220876281263800364) (lf 16308953267) (lf 16308953267)) (node (lf 6510321741) (lf 140754334449752) (lf 6510321741) (lf 6510321741)) (lf 141304359002337)) (node (node (lf 11745222791) (lf 123156577386512) (lf 11745222791) (lf 11745222791)) (node (lf 1564847) (lf 7896125293534955274286) (lf 1564847) (lf 1564847)) (node (lf 16443547813) (lf 140749300678670) (lf 16443547813) (lf 16443547813)) (lf 3342661)) (node (node (lf 352291) (lf 774711505353801756) (lf 352291) (lf 352291)) (node (lf 15638143177) (lf 1144037462869262432) (lf 15638143177) (lf 15638143177)) (node (lf 139104127590605) (lf 1153056757691367492) (lf 139104127590605) (lf 139104127590605)) (lf 11275624464)) (node (node (lf 11068316684945203691532) (lf 9298167905236374257692) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16443482329) (lf 140754333843470) (lf 16443482329) (lf 16443482329)) (lf 16443662517) (lf 112163273637964))) (node (node (node (lf 13355901063) (lf 963880284506996808) (lf 13355901063) (lf 13355901063)) (node (lf 105015642742935) (lf 1080963977670688812) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523604055) (lf 792714907404632072) (lf 8523604055) (lf 8523604055)) (lf 3195139)) (node (node (lf 1946329093) (lf 100067235446800) (lf 1946329093) (lf 1946329093)) (node (lf 1728707) (lf 138550680387708) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 1153049058022850582) (lf 16577847527) (lf 16577847527)) (lf 3424599)) (node (node (lf 125906229502117) (lf 7895981168451274506268) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249124504285601153092) (lf 1135024766727454806) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507192090799) (lf 1153056760107286632) (lf 132507192090799) (lf 132507192090799)) (lf 131954482479120)) (node (node (lf 130303739076749) (lf 963865989043896366) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254343) (lf 1130522263792844822) (lf 65426915254343) (lf 65426915254343)) (lf 140204310323383) (lf 918841537910636588)))) (node (node (node (node (lf 1335431) (lf 112162266251331) (lf 1335431) (lf 1335431)) (node (lf 131403384971407) (lf 112163072311372) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510288983) (lf 138004279984232) (lf 6510288983) (lf 6510288983)) (lf 2072827)) (node (node (lf 11476787339) (lf 1135030262339436640) (lf 11476787339) (lf 11476787339)) (node (lf 1564843) (lf 9371909854331165917228) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 7969885227341442498568) (lf 1990887) (lf 1990887)) (lf 3375389)) (node (node (lf 188425) (lf 123157516910608) (lf 188425) (lf 188425)) (node (lf 14430036103) (lf 1080981570393604182) (lf 14430036103) (lf 14430036103)) (node (lf 1080992019110232232) (lf 9076861025044543668262) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3244397)) (node (node (lf 8486322021408760414342) (lf 1135006072613863452) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624729743) (lf 9372026971011221946454) (lf 13624729743) (lf 13624729743)) (lf 132507192107241) (lf 900827138327379996))) (node (node (node (lf 4630814725) (lf 117660831891542) (lf 4630814725) (lf 4630814725)) (node (lf 132504104607917) (lf 1135024765116842070) (lf 132504104607917) (lf 132504104607917)) (node (lf 1007709) (lf 1130522267014070342) (lf 1007709) (lf 1007709)) (lf 9335178535360133824700)) (node (node (lf 774704907278172292) (lf 963856087935844368) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12684992669) (lf 105565331505198) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 1071953477733564428) (lf 7315693605) (lf 7315693605)) (lf 3457325)) (node (node (lf 990895282651824268) (lf 1135019264605519888) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13490512069) (lf 963880283634581576) (lf 13490512069) (lf 13490512069)) (node (lf 68726792233005) (lf 140753461706862) (lf 68726792233005) (lf 68726792233005)) (lf 3473789)) (node (node (lf 1044931881915957384) (lf 9298059818845317169180) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12470512451469747699730) (lf 1130533257969762312) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16175145137) (lf 1144003926019784732))) (node (node (node (lf 4764803079) (lf 123158390112352) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573461) (lf 105565197271084) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241755165) (lf 1130538761970434152) (lf 6241755165) (lf 6241755165)) (lf 141304358772929)) (node (node (lf 1224988445433233416) (lf 783720896249823248) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 17248559295) (lf 8265105211006091182126) (lf 17248559295) (lf 17248559295)) (node (lf 7449944167) (lf 1153003977911222292) (lf 7449944167) (lf 7449944167)) (lf 3342663)) (node (node (lf 1400995) (lf 900812294920405020) (lf 1400995) (lf 1400995)) (node (lf 8560262138234951729288) (lf 918844288031883336) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9298240007368016167116) (lf 1153051260267364422) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 12215148560)) (node (node (lf 11068532865973856010252) (lf 9372080982320913285148) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16443449493) (lf 1130511268542185492) (lf 16443449493) (lf 16443449493)) (lf 16443547829) (lf 131954482937968))) (node (node (node (lf 1140924423) (lf 1135017070347386952) (lf 1140924423) (lf 1140924423)) (node (lf 1107989974220161190) (lf 963875884916981804) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457348696) (lf 1153003977105915912) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935)) (node (node (lf 99516339626117) (lf 1008901980485435408) (lf 99516339626117) (lf 99516339626117)) (node (lf 11953940561512599404548) (lf 117660630548566) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 891809494249029668) (lf 16577781927) (lf 16577781927)) (lf 3440987)) (node (node (lf 8412526037914533249156) (lf 9371720694350722990108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124504285601103884) (lf 1144037463540351072) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17114734831) (lf 1153056760912593012) (lf 17114734831) (lf 17114734831)) (lf 139646432993296)) (node (node (lf 8707709976289488486540) (lf 12215287976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103366625961301253300994070) (lf 140754333909014) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1144050111280365750) (lf 1135001675037114412)))) (node (node (node (node (lf 1597579) (lf 123157383241824) (lf 1597579) (lf 1597579)) (node (lf 8781442908838841073806) (lf 138551351378044) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 729175) (lf 138005219508342) (lf 729175) (lf 729175)) (lf 2072701)) (node (node (lf 24740957921293) (lf 1135039060579942512) (lf 24740957921293) (lf 24740957921293)) (node (lf 2056363) (lf 9298239971626505338924) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 8707836055084459556872) (lf 1925315) (lf 1925315)) (lf 3522845)) (node (node (lf 5972860937) (lf 109964048269328) (lf 5972860937) (lf 5972860937)) (node (lf 48933166964805) (lf 1135030263480287328) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726091) (lf 140750643134532) (lf 15906726091) (lf 15906726091)) (lf 3457393)) (node (node (lf 128104447402149) (lf 963870386285101084) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679561) (lf 9372081019704308629600) (lf 1679561) (lf 1679561)) (lf 16175194345) (lf 963856087936163868))) (node (node (node (lf 13221568645) (lf 139650191573059) (lf 13221568645) (lf 13221568645)) (node (lf 1080969475564880044) (lf 1144037461929738336) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1810643) (lf 1130537660177088582) (lf 1810643) (lf 1810643)) (lf 14093884496544902398014)) (node (node (lf 7527046286980775231620) (lf 1144000075715018768) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8523341871) (lf 1135007173333450798) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 8707836057283482812428) (lf 15906709733) (lf 15906709733)) (lf 3457327)) (node (node (lf 12751913102) (lf 1135024762163740688) (lf 12751913102) (lf 12751913102)) (node (lf 13490512009) (lf 1080976072969683020) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639757) (lf 1153030369411907652) (lf 139104127639757) (lf 139104127639757)) (lf 3383707)) (node (node (lf 11745468587) (lf 8855355975473992138780) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 140754333794312) (lf 14430134419) (lf 14430134419)) (lf 16443662547) (lf 107213927809068))) (node (node (node (lf 4764917767) (lf 138551351337084) (lf 4764917767) (lf 4764917767)) (node (lf 1098981675319574692) (lf 1008905284121002028) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810637) (lf 140754334613612) (lf 1810637) (lf 1810637)) (lf 1157564759124345056)) (node (node (lf 149534722326536) (lf 900814488306286608) (lf 149534722326536) (lf 149534722326536)) (node (lf 1153027620231151792) (lf 9298167915131978907694) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449927719) (lf 9076861015148939018260) (lf 7449927719) (lf 7449927719)) (lf 3244363)) (node (node (lf 1315106069256880132) (lf 1080956280015552540) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12175328511995280900106) (lf 1135017070146060360) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9298226494919463764140) (lf 1153051261475323992) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 109964249595920)) (node (node (lf 95119232770189) (lf 918828893258481708) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443285653) (lf 1130537656821645332) (lf 16443285653) (lf 16443285653)) (lf 8523800663) (lf 878297596391964716))) (node (node (node (lf 110512261111943) (lf 1080976068271767619) (lf 110512261111943) (lf 110512261111943)) (node (lf 9076653868811560468630) (lf 1144019870012129324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843421) (lf 1153012773199069192) (lf 1843421) (lf 1843421)) (lf 3514795)) (node (node (lf 810733704834072708) (lf 12215287824) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 13490495621) (lf 139650863104126) (lf 13490495621) (lf 13490495621)) (node (lf 7584161893) (lf 140749300858916) (lf 7584161893) (lf 7584161893)) (lf 3440993)) (node (node (lf 10847144907794593103878) (lf 7895990175650529263644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758931085) (lf 8265105225299742343240) (lf 13758931085) (lf 13758931085)) (lf 140203773485231) (lf 878296495806578716)) (node (node (lf 61026049777679) (lf 117659825143894) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441649815) (lf 1130511269750145062) (lf 119311441649815) (lf 119311441649815)) (lf 9372058511608756486326) (lf 107214464729134))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008901984982138926) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524510375) (lf 109963377967176) (lf 97318524510375) (lf 97318524510375)) (node (lf 135804116066455) (lf 1130534359494672422) (lf 135804116066455) (lf 135804116066455)) (lf 7852597337)) (node (node (lf 900812293645844612) (lf 1144026468625399884) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 516123) (lf 8265060173910305767468) (lf 516123) (lf 516123)) (node (lf 106994141370981130044981282) (lf 1071953477465128968) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375377)) (node (node (lf 12282159239) (lf 123157382692880) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 1144024268595511368) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 1153056755543883812) (lf 128108608430249) (lf 128108608430249)) (lf 3162467)) (node (node (lf 100616656707719) (lf 100067639001116) (lf 100616656707719) (lf 100616656707719)) (node (lf 8707854107422429315212) (lf 8855446073854818779212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718383) (lf 107214464581660))) (node (node (node (lf 2483101701) (lf 139650057355299) (lf 2483101701) (lf 2483101701)) (node (lf 106114751783085) (lf 1080973873006903368) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101272279) (lf 1130531062973005892) (lf 15101272279) (lf 15101272279)) (lf 114852565098911132447113276)) (node (node (lf 95118293049483) (lf 774704900767711248) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953559221) (lf 900818893198131246) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 1153051256106614792) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 1286173) (lf 138551351017488) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 109964049170504) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1071975470382039128) (lf 1941613) (lf 1941613)) (lf 3449251)) (node (node (lf 128104984289445) (lf 900825489059938332) (lf 128104984289445) (lf 128104984289445)) (node (lf 1974497) (lf 1130485978969063432) (lf 1974497) (lf 1974497)) (lf 16175177961) (lf 1080953531236483100))) (node (node (node (lf 13221666949) (lf 112163072270412) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 7527055302971760164908) (lf 12148170899) (lf 12148170899)) (node (lf 2056395) (lf 1130534362850115672) (lf 2056395) (lf 2056395)) (lf 1153061709118554302)) (node (node (lf 9961448974183116652550) (lf 12886278160) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12819292335) (lf 1080969475363045422) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 1153003977508569102) (lf 15906676933) (lf 15906676933)) (lf 3178821)) (node (node (lf 15033958556) (lf 1135039055815114768) (lf 15033958556) (lf 15033958556)) (node (lf 13490495625) (lf 1144031965311123542) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091597) (lf 1153051260133146692) (lf 139104396091597) (lf 139104396091597)) (lf 89620666875920)) (node (node (lf 8633859947400709554314) (lf 9298122869240100470812) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16443400389) (lf 140754333827084) (lf 16443400389) (lf 16443400389)) (lf 2007157) (lf 109962437656611))) (node (node (node (lf 13355786375) (lf 139651064529022) (lf 13355786375) (lf 13355786375)) (node (lf 100617327796375) (lf 918834391085056044) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353181) (lf 140754334695542) (lf 16980353181) (lf 16980353181)) (lf 1157563658807279808)) (node (node (lf 945853788350218387) (lf 1135001672419213328) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1614019) (lf 112162401321036) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1153029266813255702) (lf 16577798375) (lf 16577798375)) (lf 3490125)) (node (node (lf 125906229469349) (lf 819749700650762268) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663115) (lf 1144026468424073292) (lf 1663115) (lf 1663115)) (node (lf 13503521126143666995246) (lf 9003074085033454960744) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 123151745310736)) (node (node (lf 103915728511117) (lf 98967724818478) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098999269451923604) (lf 882787998591647766) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 140204310421687) (lf 900827139401121836)))) (node (node (node (node (lf 1335429) (lf 12886376515) (lf 1335429) (lf 1335429)) (node (lf 131403519221927) (lf 138550680289404) (lf 131403519221927) (lf 131403519221927)) (node (lf 1108003719927611542) (lf 138001864065092) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1693418338862825560)) (node (node (lf 5033271307) (lf 1144031961552699459) (lf 5033271307) (lf 5033271307)) (node (lf 1548459) (lf 8265105209906579554348) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 8560172030501967134728) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 1543675913) (lf 12886392848) (lf 1543675913) (lf 1543675913)) (node (lf 14430052551) (lf 1135019268364009548) (lf 14430052551) (lf 14430052551)) (node (lf 1080992019110461640) (lf 1153029267886997542) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178857)) (node (node (lf 6715398561535624495238) (lf 963869286773473308) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1958087) (lf 9372081008709192351820) (lf 1958087) (lf 1958087)) (lf 202317723713644) (lf 105563585798172))) (node (node (node (lf 4630618117) (lf 12886392899) (lf 4630618117) (lf 4630618117)) (node (lf 132504104607919) (lf 1135019267558703180) (lf 132504104607919) (lf 132504104607919)) (node (lf 778333) (lf 140750642249755) (lf 778333) (lf 778333)) (lf 9445872513900345131196)) (node (node (lf 112710479093893) (lf 105563585478672) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685058221) (lf 1080962878293278766) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 972874285931233292) (lf 7047258149) (lf 7047258149)) (lf 3326247)) (node (node (lf 10478164998020038606860) (lf 963882476215304208) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57730333745161) (lf 131954281726064) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930605) (lf 1108013063494090856) (lf 68727060930605) (lf 68727060930605)) (lf 3391869)) (node (node (lf 1044931881915957412) (lf 1144019868938387484) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 131956429390024) (lf 1130512367248523272) (lf 131956429390024) (lf 131956429390024)) (lf 16175177905) (lf 1134992876326379548))) (node (node (node (lf 1006706695) (lf 117660629778499) (lf 1006706695) (lf 1006706695)) (node (lf 16308920467) (lf 9297942734051098345516) (lf 16308920467) (lf 16308920467)) (node (lf 8389402717) (lf 1130533264412213352) (lf 8389402717) (lf 8389402717)) (lf 141304359002305)) (node (node (lf 1171591) (lf 131952670539792) (lf 1171591) (lf 1171591)) (node (lf 17114325167) (lf 8855355985369596788782) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 1153040261392826382) (lf 15369543845) (lf 15369543845)) (lf 3162439)) (node (node (lf 417827) (lf 783718704608559132) (lf 417827) (lf 417827)) (node (lf 14564270217) (lf 1135039059707527280) (lf 14564270217) (lf 14564270217)) (node (lf 139104127590573) (lf 8560262136579375169606) (lf 139104127590573) (lf 139104127590573)) (lf 107213926793232)) (node (node (lf 11068532865973856059428) (lf 9371954881531346681884) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14832836757) (lf 1130485979774369812) (lf 14832836757) (lf 14832836757)) (lf 16980549861) (lf 123156577935456))) (node (node (node (lf 13356032135) (lf 1008916280780783688) (lf 13356032135) (lf 13356032135)) (node (lf 135802505322663) (lf 1135007173199233068) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 1153002877594271752) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 99516339626131) (lf 105564793585680) (lf 99516339626131) (lf 99516339626131)) (node (lf 1613893) (lf 139650192015486) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 9076861016248450646038) (lf 16040911047) (lf 16040911047)) (lf 3490135)) (node (node (lf 125906229436549) (lf 8264916049926136627228) (lf 125906229436549) (lf 125906229436549)) (node (lf 12249052438445024641036) (lf 1144031965982212182) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140203907735783) (lf 9076870070726705397868) (lf 140203907735783) (lf 140203907735783)) (lf 138549404860432)) (node (node (lf 6936768500368374268044) (lf 1008901985317683246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 1130531059885998102) (lf 48934106488855) (lf 48934106488855)) (lf 140204310192311) (lf 1008900885470511148)))) (node (node (node (node (lf 1597575) (lf 112163273736268) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 117660630450262) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510288983) (lf 138004548419692) (lf 6510288983) (lf 6510288983)) (lf 2089211)) (node (node (lf 909820592747806859) (lf 1135030259721961539) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 2056383) (lf 8855446056262632734764) (lf 2056383) (lf 2056383)) (node (lf 1892547) (lf 8560181037701221892104) (lf 1892547) (lf 1892547)) (lf 3391773)) (node (node (lf 5972877321) (lf 131953610063888) (lf 5972877321) (lf 5972877321)) (node (lf 15503777927) (lf 1135024765922148438) (lf 15503777927) (lf 15503777927)) (node (lf 1080992018976014504) (lf 891820490170613828) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342703)) (node (node (lf 8486322024707295297670) (lf 1144013271868620828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040681615) (lf 9372081014206750490710) (lf 16040681615) (lf 16040681615)) (lf 141303419363565) (lf 918823944650850332))) (node (node (node (lf 9463472261) (lf 123158390030432) (lf 9463472261) (lf 9463472261)) (node (lf 132504104607913) (lf 1144031964371599446) (lf 132504104607913) (lf 132504104607913)) (node (lf 778315) (lf 1130531063107223622) (lf 778315) (lf 778315)) (lf 2089087)) (node (node (lf 918820095354028164) (lf 1008892084880637968) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16980091053) (lf 918834391219273774) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 1098975075497836556) (lf 7852564549) (lf 7852564549)) (lf 3506477)) (node (node (lf 1237135) (lf 1144026463994478608) (lf 1237135) (lf 1237135)) (node (lf 110514274869385) (lf 1144024268729729096) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016382146554406048989228) (lf 140753864360052) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506557)) (node (node (lf 1044931881915941000) (lf 9371846795140289593372) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1761491) (lf 1130534357481406472) (lf 1761491) (lf 1761491)) (lf 17248952497) (lf 1144000075715338268))) (node (node (node (lf 2617368583) (lf 131954281152547) (lf 2617368583) (lf 2617368583)) (node (lf 103915996881045) (lf 900818893063913516) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369885) (lf 140754334580840) (lf 8389369885) (lf 8389369885)) (lf 141304224686305)) (node (node (lf 1224988445433233416) (lf 98967589584912) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953559217) (lf 9298122879135705120814) (lf 12953559217) (lf 12953559217)) (node (lf 7047274567) (lf 972874286468104212) (lf 7047274567) (lf 7047274567)) (lf 3424585)) (node (node (lf 1466531) (lf 918826693429919772) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 963880284305670216) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167084) (lf 1153055658313941062) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 12886237200)) (node (node (lf 97318390292645) (lf 98967590600748) (lf 97318390292645) (lf 97318390292645)) (node (lf 16443482309) (lf 1130512368053829652) (lf 16443482309) (lf 16443482309)) (lf 1135041812513980596) (lf 138549740724348))) (node (node (node (lf 1140924421) (lf 1144024269602144328) (lf 1140924421) (lf 1140924421)) (node (lf 1107989974220161174) (lf 1008911881190768684) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 193520556818524) (lf 792723703497785352) (lf 193520556818524) (lf 193520556818524)) (lf 3416479)) (node (node (lf 10537312389) (lf 1080959575597105168) (lf 10537312389) (lf 10537312389)) (node (lf 13758963909) (lf 123158188687456) (lf 13758963909) (lf 13758963909)) (node (lf 15503777959) (lf 972874287541846052) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 810743600907665436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980293) (lf 1135039060378615920) (lf 13758980293) (lf 13758980293)) (lf 140203907735727) (lf 92369916755996)) (node (node (lf 8707709974640019669132) (lf 12886376616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151126) (lf 138000521789476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1144050111280234678) (lf 1135014320024813612)))) (node (node (node (node (lf 1597587) (lf 123157382692931) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651726) (lf 139650863005822) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510288969) (lf 17181925552) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675347548)) (node (node (lf 42333143965709) (lf 1144046259834699888) (lf 42333143965709) (lf 42333143965709)) (node (lf 1126004373065187498) (lf 9372026947921477763116) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1925283) (lf 1153040260990173192) (lf 1925283) (lf 1925283)) (lf 3178789)) (node (node (lf 729109) (lf 112163071557648) (lf 729109) (lf 729109)) (node (lf 57729259987013) (lf 1144037462735044704) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 1044943977013116998) (lf 15906726059) (lf 15906726059)) (lf 3482023)) (node (node (lf 97318121824393) (lf 1008906382558887964) (lf 97318121824393) (lf 97318121824393)) (node (lf 1843405) (lf 9372081028500401651824) (lf 1843405) (lf 1843405)) (lf 132507192074417) (lf 963877533110681628))) (node (node (node (lf 10000375941) (lf 139651064447102) (lf 10000375941) (lf 10000375941)) (node (lf 1080969475564880040) (lf 1144052855092527228) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1810635) (lf 1130538759688732742) (lf 1810635) (lf 1810635)) (lf 14093884496544365527102)) (node (node (lf 918828892453707908) (lf 94569274638352) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953575607) (lf 1144014372588208174) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 1153040261258608652) (lf 16443580645) (lf 16443580645)) (lf 3359035)) (node (node (lf 1581213) (lf 1144031961552699408) (lf 1581213) (lf 1581213)) (node (lf 119310502125705) (lf 1135019268498227276) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639725) (lf 8560262135479863541828) (lf 139104127639725) (lf 139104127639725)) (lf 3408255)) (node (node (lf 11611234443) (lf 9298077833243826683932) (lf 11611234443) (lf 11611234443)) (node (lf 16309182611) (lf 138000521592844) (lf 16309182611) (lf 16309182611)) (lf 16577880275) (lf 95668787241006))) (node (node (node (lf 4765048839) (lf 138551351017539) (lf 4765048839) (lf 4765048839)) (node (lf 1098981675319574676) (lf 1080962878159061036) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2072797) (lf 1130538762373087342) (lf 2072797) (lf 2072797)) (lf 1157564759124345024)) (node (node (lf 10134659219) (lf 918828887084204048) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 9371954891426951331886) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 7305658333195195957270) (lf 7986798663) (lf 7986798663)) (lf 3342667)) (node (node (lf 99517413531813) (lf 1134999475544096796) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679563) (lf 963882483328925772) (lf 1679563) (lf 1679563)) (node (lf 9298240007367613317292) (lf 1153052360986968152) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 112155286855696)) (node (node (lf 130303739125925) (lf 963864889532268588) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098999269854691524) (lf 1130538756333289492) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 7986798679) (lf 98967590559788))) (node (node (node (lf 110512261111941) (lf 1080976073842098252) (lf 110512261111941) (lf 110512261111941)) (node (lf 516157) (lf 8265042159511796252716) (lf 516157) (lf 516157)) (node (lf 17248821465) (lf 882802293115224072) (lf 17248821465) (lf 17248821465)) (lf 3178761)) (node (node (lf 1237015) (lf 12886376464) (lf 1237015) (lf 1237015)) (node (lf 125907571875973) (lf 963880283500363848) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258185) (lf 1153029267752779812) (lf 7047258185) (lf 7047258185)) (lf 3473761)) (node (node (lf 1324114368157466630) (lf 8264925057125391384604) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15906611405) (lf 8265105227498765598796) (lf 15906611405) (lf 15906611405)) (lf 16040943791) (lf 783715955829489692)) (node (node (lf 11142112669538808283150) (lf 123157383282784) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804250415255) (lf 1130512369261789222) (lf 135804250415255) (lf 135804250415255)) (lf 7986913369) (lf 100067236405294))))) (node (node (node (node (node (lf 1106053) (lf 1008913530592428078) (lf 1106053) (lf 1106053)) (node (lf 131403519221931) (lf 112162401222732) (lf 131403519221931) (lf 131403519221931)) (node (lf 1108004270019068102) (lf 1130537658029604902) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 958569)) (node (node (lf 109962438189190) (lf 1080981565829988419) (lf 109962438189190) (lf 109962438189190)) (node (lf 94905178124558540946620442) (lf 8855355984270085161004) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892581) (lf 140749300629512) (lf 1892581) (lf 1892581)) (lf 3408145)) (node (node (lf 14429642887) (lf 131953475846160) (lf 14429642887) (lf 14429642887)) (node (lf 12027736542807803314182) (lf 963882482523619404) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789388457) (lf 972874287676063782) (lf 132506789388457) (lf 132506789388457)) (lf 3195235)) (node (node (lf 127005875314855) (lf 105565197139996) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663175) (lf 9298167931624653324364) (lf 1663175) (lf 1663175)) (lf 9372026984762366017710) (lf 100066027659292))) (node (node (node (lf 4630585349) (lf 139650057355331) (lf 4630585349) (lf 4630585349)) (node (lf 132503030849709) (lf 1135017068535447624) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384969) (lf 1130533261996294212) (lf 14564384969) (lf 14564384969)) (lf 141304224719085)) (node (node (lf 112710479093899) (lf 783712100156669968) (lf 112710479093899) (lf 112710479093899)) (node (lf 12953559213) (lf 918833291707645998) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 1153052355618258952) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 10478020865789331144716) (lf 139650862661648) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57730333745221) (lf 112163072426060) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930667) (lf 1108004267401068632) (lf 68727060930667) (lf 68727060930667)) (lf 3187075)) (node (node (lf 128104447385737) (lf 918839887569453084) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174915785) (lf 1130494775062216712) (lf 16174915785) (lf 16174915785)) (lf 132507057856689) (lf 1080949679992627228))) (node (node (node (lf 13221798021) (lf 112163071557699) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 7895990184446622285868) (lf 16308936883) (lf 16308936883)) (node (lf 137453719142602) (lf 1130537661385048152) (lf 137453719142602) (lf 137453719142602)) (lf 1148555360443678910)) (node (node (lf 1171595) (lf 112161460944912) (lf 1171595) (lf 1171595)) (node (lf 1564855) (lf 1135012670891589678) (lf 1564855) (lf 1564855)) (node (lf 15906676901) (lf 972874286065451022) (lf 15906676901) (lf 15906676901)) (lf 3195205)) (node (node (lf 303139) (lf 1144046255204073488) (lf 303139) (lf 303139)) (node (lf 119310502109321) (lf 1080987068085960800) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091565) (lf 1153052359644790852) (lf 139104396091565) (lf 139104396091565)) (lf 85766403489808)) (node (node (lf 1417261) (lf 9371909845535072895004) (lf 1417261) (lf 1417261)) (node (lf 14161584277) (lf 138000521609230) (lf 14161584277) (lf 14161584277)) (lf 16980549875) (lf 109964250382408))) (node (node (node (lf 11208351879) (lf 918844288233209928) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 963870387358842924) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510338135) (lf 1152998479547695112) (lf 6510338135) (lf 6510338135)) (lf 3162371)) (node (node (lf 1220629) (lf 1144008871808172048) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 117659959459926) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1153030366324899862) (lf 15638257863) (lf 15638257863)) (lf 3162451)) (node (node (lf 125905424130181) (lf 864785696924467228) (lf 125905424130181) (lf 125905424130181)) (node (lf 1679437) (lf 1008923977160851542) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 9076861061328427384936) (lf 140203907735787) (lf 140203907735787)) (lf 123158389325840)) (node (node (lf 130304007577741) (lf 100067236446254) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269854576788) (lf 1130511268676403222) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 135805995245751) (lf 918828892922937388)))) (node (node (node (node (lf 1597573) (lf 13087801524) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 139650191917182) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777753) (lf 138001998282822) (lf 1777753) (lf 1777753)) (lf 1024123)) (node (node (lf 9597722763) (lf 1144031966183538774) (lf 9597722763) (lf 9597722763)) (node (lf 2056381) (lf 8855401020266358947884) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 8707745983091911983112) (lf 1876131) (lf 1876131)) (lf 3408153)) (node (node (lf 188437) (lf 112162400469008) (lf 188437) (lf 188437)) (node (lf 118210990497927) (lf 1144026467618766924) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992019110461608) (lf 1153040263003439142) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3211625)) (node (node (lf 8486322024707362447522) (lf 1008905283047260188) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630351) (lf 9298167937122211463254) (lf 1630351) (lf 1630351)) (lf 202317723713640) (lf 107215269888028))) (node (node (node (lf 2483200005) (lf 13087801526) (lf 2483200005) (lf 2483200005)) (node (lf 106114751766697) (lf 1144026466813460556) (lf 106114751766697) (lf 106114751766697)) (node (lf 761939) (lf 140750642700356) (lf 761939) (lf 761939)) (lf 9445872513900345000124)) (node (node (lf 112711552835717) (lf 900805692213133328) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685058205) (lf 1135006073821823022) (lf 12685058205) (lf 12685058205)) (node (lf 7852630117) (lf 1044931879969292300) (lf 7852630117) (lf 7852630117)) (lf 3375405)) (node (node (lf 10537312397) (lf 1008918473160097808) (lf 10537312397) (lf 10537312397)) (node (lf 12101460469257547055112) (lf 138551351492732) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129722466349) (lf 1108015262517346412) (lf 62129722466349) (lf 62129722466349)) (lf 3416479)) (node (node (lf 8560081976655523119240) (lf 7896107269240841109532) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1728595) (lf 1130522262853320712) (lf 1728595) (lf 1728595)) (lf 17248952553) (lf 1135014318951071772))) (node (node (node (lf 1543577607) (lf 123158188548192) (lf 1543577607) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 9371729710346070769708) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510321693) (lf 1130534363923857512) (lf 6510321693) (lf 6510321693)) (lf 141304358904033)) (node (node (lf 1433743) (lf 138549740404752) (lf 1433743) (lf 1433743)) (node (lf 2089151) (lf 9298077843139431333934) (lf 2089151) (lf 2089151)) (node (lf 9003074085041038983332) (lf 8707908115977032499214) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211591)) (node (node (lf 1351843) (lf 98967322066972) (lf 1351843) (lf 1351843)) (node (lf 15638012041) (lf 1144046258962284656) (lf 15638012041) (lf 15638012041)) (node (lf 130307497500845) (lf 1153040265150922822) (lf 130307497500845) (lf 130307497500845)) (lf 12080930832)) (node (node (lf 11068532857727317475340) (lf 9298239962830412316700) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16443449541) (lf 1130494775867523092) (lf 16443449541) (lf 16443449541)) (lf 139104664461493) (lf 123158389915744))) (node (node (node (lf 7305658333200028598407) (lf 1080973874818842696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135801968320663) (lf 1144014372453990444) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348696) (lf 6124994647185017716744) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227907)) (node (node (lf 10537312403) (lf 918829986595848208) (lf 10537312403) (lf 10537312403)) (node (lf 97926681079912863791333380) (lf 109964049154120) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 792724804888477732) (lf 16040911015) (lf 16040911015)) (lf 3359067)) (node (node (lf 6641602578041397330052) (lf 8855211860285916020764) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124496039062568972) (lf 1080987068757049440) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194343) (lf 9076897092324469669996) (lf 16175194343) (lf 16175194343)) (lf 138546787147792)) (node (node (lf 8707709976289488486564) (lf 1135002774884286510) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65426780905495) (lf 1130537656955863062) (lf 65426780905495) (lf 65426780905495)) (lf 135805189939383) (lf 1008913530458210348)))) (node (node (node (node (lf 1204363) (lf 117659824472131) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 123158188589152) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973401673) (lf 138004682637422) (lf 5973401673) (lf 5973401673)) (lf 2056435)) (node (node (lf 1155085) (lf 1135030264486920288) (lf 1155085) (lf 1155085)) (node (lf 1466539) (lf 9298167914032467279916) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 1153030365385375752) (lf 1892515) (lf 1892515)) (lf 3473693)) (node (node (lf 729111) (lf 138550679928848) (lf 729111) (lf 729111)) (node (lf 8486466154191170060422) (lf 1144031965176905814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 972885283463430212) (lf 7449976939) (lf 7449976939)) (lf 3375473)) (node (node (lf 97318121824421) (lf 105565331357724) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040648847) (lf 9298240000213807661152) (lf 16040648847) (lf 16040648847)) (lf 16175194349) (lf 918820090991370268))) (node (node (node (lf 10000343173) (lf 138550679928899) (lf 10000343173) (lf 10000343173)) (node (lf 864788446912544936) (lf 1080987067146436704) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 680011) (lf 1130533262130511942) (lf 680011) (lf 680011)) (lf 14093884496544902529118)) (node (node (lf 918828891447050372) (lf 1080949679992307728) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16980091037) (lf 963870387493060654) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 1107982274752593932) (lf 7852564517) (lf 7852564517)) (lf 3359023)) (node (node (lf 1564823) (lf 1008923970718318608) (lf 1564823) (lf 1564823)) (node (lf 14564270279) (lf 963882482657837132) (lf 14564270279) (lf 14564270279)) (node (lf 139104396091627) (lf 7969885260326791331908) (lf 139104396091627) (lf 139104396091627)) (lf 3539325)) (node (node (lf 1400875) (lf 7896125283639350624284) (lf 1400875) (lf 1400875)) (node (lf 1990867) (lf 1130537656016338952) (lf 1990867) (lf 1990867)) (lf 7986913395) (lf 1144021518205829148))) (node (node (node (lf 4764852231) (lf 131954281570416) (lf 4764852231) (lf 4764852231)) (node (lf 134702322458773) (lf 918833291573428268) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843421) (lf 1130537662727225452) (lf 1843421) (lf 1843421)) (lf 141304224686273)) (node (node (lf 149534722342924) (lf 100067101212688) (lf 149534722342924) (lf 149534722342924)) (node (lf 17248559293) (lf 9371909855430677545006) (lf 17248559293) (lf 17248559293)) (node (lf 7047274535) (lf 1153040261795479572) (lf 7047274535) (lf 7047274535)) (lf 3457353)) (node (node (lf 1351717) (lf 963862689703706652) (lf 1351717) (lf 1351717)) (node (lf 7181279307) (lf 1008916280579457096) (lf 7181279307) (lf 7181279307)) (node (lf 8855504637150434525356) (lf 1153049062452035672) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 12885450768)) (node (node (lf 97318390292621) (lf 100067102228524) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832672917) (lf 1130522263658627092) (lf 14832672917) (lf 14832672917)) (lf 2023543) (lf 138551552704636))) (node (node (node (lf 4899086345) (lf 963882476215304259) (lf 4899086345) (lf 4899086345)) (node (lf 1107986125593821334) (lf 1080969475228827692) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 193520556818520) (lf 1153011673687425032) (lf 193520556818520) (lf 193520556818520)) (lf 3449251)) (node (node (lf 12147990677) (lf 1135002771930857488) (lf 12147990677) (lf 12147990677)) (node (lf 125907840344261) (lf 131954281709680) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 1044931881579905060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375457)) (node (node (lf 1368103) (lf 819750800162406428) (lf 1368103) (lf 1368103)) (node (lf 14832738501) (lf 1144046259633373296) (lf 14832738501) (lf 14832738501)) (lf 16175194287) (lf 107213659275292)) (node (node (lf 8707709976289488437388) (lf 109963243749448) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215052822) (lf 140754334023716) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1112522164304265398) (lf 1144008871808172067)))) (node (node (node (node (lf 7158066364012550996100) (lf 123158390014048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715618958) (lf 918844286421270600) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510288969) (lf 891820483057057819) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675347516)) (node (node (lf 42334217707533) (lf 1144052852273938499) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094009373) (lf 9372080991117006307372) (lf 4094009373) (lf 4094009373)) (node (lf 1990851) (lf 1153049057083326472) (lf 1990851) (lf 1990851)) (lf 3195173)) (node (node (lf 729097) (lf 117660629778448) (lf 729097) (lf 729097)) (node (lf 40136939708425) (lf 1135039059573309552) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 140750777352262) (lf 16040943787) (lf 16040943787)) (lf 3539313)) (node (node (lf 128104984289447) (lf 1080963976596946972) (lf 128104984289447) (lf 128104984289447)) (node (lf 1974477) (lf 1130480481410842632) (lf 1974477) (lf 1974477)) (lf 17248952559) (lf 1008895937198424092))) (node (node (node (lf 11074117765) (lf 109964049014856) (lf 11074117765) (lf 11074117765)) (node (lf 1080969475564863656) (lf 810743601981407276) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2056413) (lf 140754334302278) (lf 2056413) (lf 2056413)) (lf 115457101795695841518534718)) (node (node (lf 1171471) (lf 95668786282512) (lf 1171471) (lf 1171471)) (node (lf 12953575599) (lf 918839888777412654) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 9076861010750892507148) (lf 15638241477) (lf 15638241477)) (lf 3391803)) (node (node (lf 1843357) (lf 1080987063388209168) (lf 1843357) (lf 1843357)) (node (lf 128106595147913) (lf 1144026467752984652) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900154029) (lf 1153040265016705092) (lf 130307900154029) (lf 130307900154029)) (lf 3441023)) (node (node (lf 15772000427) (lf 9371864809538799108124) (lf 15772000427) (lf 15772000427)) (node (lf 14564352197) (lf 1130512367516958732) (lf 14564352197) (lf 14564352197)) (lf 16577880243) (lf 12080971939))) (node (node (node (lf 9597689991) (lf 138551552901244) (lf 9597689991) (lf 9597689991)) (node (lf 1098977826827436180) (lf 1135006073687605292) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810589) (lf 140754334629998) (lf 1810589) (lf 1810589)) (lf 1157564759124213952)) (node (node (lf 12013707411) (lf 963864884028997648) (lf 12013707411) (lf 12013707411)) (node (lf 581699) (lf 9298239972726016966702) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 891809493309505558) (lf 7986798631) (lf 7986798631)) (lf 3391821)) (node (node (lf 95119098552453) (lf 1144006674798854172) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772262603) (lf 1008918479602712652) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 1153055659521900632) (lf 1957999) (lf 1957999)) (lf 112163272884240)) (node (node (lf 130303739125901) (lf 1008900885806055468) (lf 130303739125901) (lf 130303739125901)) (node (lf 990910679371776148) (lf 140754333892628) (lf 990910679371776148) (lf 990910679371776148)) (lf 69826975260759) (lf 107214464712748))) (node (node (node (lf 92368171745412) (lf 1135019264605519939) (lf 92368171745412) (lf 92368171745412)) (node (lf 499755) (lf 9298059827641410191404) (lf 499755) (lf 499755)) (node (lf 1843417) (lf 891809492369981448) (lf 1843417) (lf 1843417)) (lf 3211529)) (node (node (lf 5838659603) (lf 109963242962960) (lf 5838659603) (lf 5838659603)) (node (lf 15369609413) (lf 1008916279774150728) (lf 15369609413) (lf 15369609413)) (node (lf 7584161865) (lf 1153040262869221412) (lf 7584161865) (lf 7584161865)) (lf 3490145)) (node (node (lf 100617059377319) (lf 8855220867485170778140) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906480269) (lf 8855401037858544992332) (lf 15906480269) (lf 15906480269)) (lf 17114718439) (lf 783712101566103580)) (node (node (lf 11142328850567594852390) (lf 138550546071676) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804116164807) (lf 1130522264866586662) (lf 135804116164807) (lf 135804116164807)) (lf 974965) (lf 105564794544174))))))
set_option maxRecDepth 524288 in
private def p26375 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a56151869486070b941814dcb80d2372a739c4f11ce5082e033820a9bf30b246fc40b98c2a02e26dbc06d1b6d37561728dd49aff11846bf4e9786f60c0a74ac297052609ca0fbc01f092a06420f8c1f1051a07da178c32705e13a4e01882f09d2304bc07d8017016509e619e82e707f209e2746c0631d190e0626283809b0f0b146c34e8f81ba3a3a356c6c10d593a3e137810a9d1b067403f4e8b8076017c0404e7b89d639ea744c10b001601fa743c4eb0a32128a6e5c15104de372a178c2dd09560bc2742c2d902890f5e71d85f0878f0f5c1e34e83829207ec0bd4e81855e05120bec14902f939fe0a484d702f939f610681949c8f052472b81fb1c8d39ee32085f09cf3034403c419580d2054413781949cef135418346f38192007a375c3f108721bac39286f29c73135471c4e758b0a37aa1e1c3c3088d39ce173806b080a0c5a738c45b07c139be022830307ae39b26f8c4691be139b61ae84469cd70c640404e69806e0212733c03b01011af639d86bd050d081e103829c9ca716e42f843ed87da394a2c9c4bb0a32164c2ab4e5385be13847294daf82a236ba1f3c03701010f8e1f1843b07cd137602e84dc9ccb0a9c0f64e63806e01fa729ce491c7e0c22394c4bd09ca143a363c6c70e5201747294e61806a01fa72fc03501013976220840687030b94020838089bb137471f8e4c9cb7145c29a4de5825e02d2105c20b1bc938fe71f86d087030e0418143ff87fe111a72cc2dd05e1395e26c83069cab04bc01e80b484db014c26e426784ce09b414e47078e521c1c242419382a2064a729c6cf1c25075e01e812f0122075c0594e4b829201447254e5185ba009c1784e4f83860a72726c1491c97137c0be4e49829213840be4e478da238fc0bd44dd85be13741f583089c8b08346f24e43876a10320f2c1e503ae0a72720cdb10d9d38fe37a86aa9c7b017c030813a9c3b13ac3208e1d1c7712642c34e39860e380c3864e37876a102a6fdc03d025e386213cc4f100ca0c5a13bc277052209e2354c1471bf5098e0a482628d0700e40328084818b031435487210d05098e26b805902f9097e131828b04bd38d618684069b5f01b46d74db9859a36e22aecaf90542294a0b7c14f007e05ba2acc0dd01f512262ae84890ab138ce3078451013e10c429981d11c631ccc359c71d0d6538be2668174878f0f1c2234e2d811e02ca715c5b90ba938a616282709c4f121c24485869c4b027c4dc46cd84a603ea0acc7270d9a0c1a015c147005607240ac4e2381ee0972710c08f003d17e630a86130cbd17d62fa84930bf1387e0a8819589e606521b9c2bf06e5387627586410be5386e0f781f7037a02d270cc08f016937b61db85c29a5b37b46964e1782a606f400f4e158026128a709c4e1060f0b7c1834e1185be01741844e0f84860a72706c15109de128a705c6a50cf938260dd82169afb183c6be4e078946185c2de84468e5b138c28746758e5a19d4391c6f908e519de33b87229c0b113430e42ef85ba0bba701c7270d9938060a381588c3f183c30f4dff80c2020230ec60f0c3916ee30b85ba9bfb076414e45bb8b76111a6fdc4ad005e056a05ec5d10c5d02e61678644801302e400480bc9bf318542f686429bef17342e384a29beb18442ed863688630a84299862286e706ec112821c86df0dbc21883729be711442958d7c8cdb0b0c322463188c218c2044c6130c5e18c42dc84c30945021e0448007010d19ae002866d0cd537c623a863d1bdf35e437b46918e4a1a426f1c47f07f6378a696cd210c0634b26f6c60b0c02349a6f5c2cd0c8d37a6260819b0a2119ce17386729bcf0f141ea84469bcb0544274819f03211a8e13786a29bc70cdc2154de184960a7219cc2e70672139c18b4ddf848609ca6eec0dd0215191e30a86469bb70b5414e4dd9876a111a6ebc45b088d10061c38401088d3756266804706051b2637a86c88d3f1ca434f46a38b7217da339c3fb066e0c5a104c6730d45081610482050539373e1c78dce9ba711542278a969ba3131c2ab4dcf871a08726e6c615032a13bc27986469b9713cc0c94dc982a206526e3c1bb044608726e2c1bb0446370e2c28dc1819e0872077c0f501de007a6dfc0cf037608726dec45b07bd36ee6d584749b7318542c286449b6f054427a81949b6b19243288b708ca736d4329864f16c136d65c2865116bd1c4e39087129b67184c3184db18e521b1a6d7c4f503251ba639d86e89b5b1a2c37c46b18e5e1ac26d5cd7b0df11bb638086ec9b5319dc3754da784520b6a6d2c6c90dea1a826d1c461070936861538d909b3f1b1c394870e9b3b14642aa471b8e3616326cdc1bb04313666272850c8a2b0f2422345138a26121c28a4d978d321cd239cc0970a4a364238dc7390e761c5a33cc6790e35362614f8d889b2b35e43954d9382a6055414e4d91837607ca6bfc613056a154431946958c1e35fa345c72f0d2919ee33d868a9b1f057415681ec9b1b0ba417584469b1714b40e84d8988aa14b43114d87848636160dd82ad0539360e0918455025536060ae823c9aff115431047058d3a1a9639386a48cd319a438284848d771c7435d46b78e761ada6bec58d0c461c646bdc72f0e5935e639d87389aef025c0f94d75855a07ba34cc67b0d3111e6091809b025a035c34a872f0d0d11de23c842d08ed) (q (ReplayFast.packedGroup 6 0x8e0ac8d6700ae328c01280270046340c6a18cdb099a1bbc1a083db068e35620acc1591a5d3b3e25f83430ddf010437743938726111a397c12f1c59082e25e850c82b335b402b8ca304163b9465f8eeb033e344c26d81591d9e334404580d10e5d3b3e767805719460c8c18f8ede82b335b4775819f1a26136c0d28d0300ae328c7728cbf0042082c2d9817b19a20e3c6a881590d8a047c08c8d5919b60d2c23f83d1075a350c1b38eed89720bba0bdc4db004203440bd44b7896e051a183c31f060d3bae02b8ca31daa0d2c76b4ee986be148a773c24304e9082e02b8ca300a20134689820b19a13b9602b8ca318b2047c08c8d5919b600f428a83c29dc7334476ec0571946044c76e4ee18232336a76fc1191a863a746ac4edd826a33b2705c4bf1a8505ee0fd80791c1605ea765cecb19d93b6e36883069db30e3c6684ed7823e356276ac5b30a253b4602b811319453b3627a81909d97043466d4ec988fe10aa6cfc2ef1b3e1402759c031028d3ac602c817c9d3b0f4466d4e93855a3642365c4c102e11b1e01886c684131b2c104814680af015c6974e8b89c63a7273fc03901011b0e01c81f0867b13340b9405780ae0c6419e8d1305e306740434057867a344c0ce80571da6356202bc33d1a26018c0ce8eb11a86015c66d86c3197e00a47458cd11d2635b473f8d511cae1b3c6d882f11cb2359c25284e9069e16cc2884eb180760d1404146c39d16334419e8d131d2635b473f8d511cae1b3c6d8819d00c6015c66d803501060d3c1a683451ace35643618d429d1b13340b84e7f867a344c0ce833b010d0cf619e8d67069e39fa6b8c1e102e10cf619e8ec8868f18146b7433d9ae2015c66d8e7f068e0cf41a88d431aa2359c01884ab0d8d39fe0438e8b19a2015402b8cdb0352068c6b38d0309ae1aa4758869c9ae33a2c668805500ae336c18c8d711a8600c47468d03097239fa746c3191d1935c618c8d711a063a360d180869ae3015c66d83191ae20f3c6b78e8b19a2015401784b71cff051c34e86a51cfe3a8c6b34d7186323a2c668805500ae336c6ac8d711ace0c8426b83271aa2350c032803b0106068c68186a90d3a1a940bd81fb071a35b26b8c3191d45015e02b8d5100ca3acc6ac833d07cd015e7598d59006e3a34689805707ce021c03081a904ee359c6b8831d07a2350a6b8cb2505b235c202bceb31ab20d446b38e8b00ae3342759c037022e33b4030807f0352182c6b346c78d8e3962745ced10352359c7458d431d660c747674eb39da2068c68181a91ace06746898ecb006e336c354869d1d663b3a745ced10352359c7668e8a9da33b44769c34d010d3b4602f8ed119b63b246b3820b1a263b4c6a180311d9600e468184b9010e0c6419f8e590d8e3542769c03b0692020a768c05f1cc53b2e02f807f010206a47658d669d9f0e3c6a84ecd868e3b22765c34d1d93182c6ac4ec789ae05ea762c2151d8713bc6e4473b842a1cea356c101003d0f0e1e683c28d4713cc35143d985d20f620efc1df0a3a1ab2760c2bd05b51b6623986d90df13afe12182589d7b13cc0c84de58386128a369c60b19ed14561ae83651bc90f661ec85148d5b02440e240578632384c36986ad00ae39fa75dc59d0e593ae6164829c847f0b6411f4eb780c201fa75ac12502893ace7018e129d631a940be4eaf81e20392756c5b91cf53aae163813a9d5300ec753c4bf06053a96121825a9d4706a40434ea1807601940404e9f848a039274ec5990a193a6e0d08e9780c6020a729c4e51ca5390672083089d2706740318d889d2301943904e8f86c20252737ce47095600c43878db11cb1391e25585009c6713b418b4df59c2637ce71f8e489b9b12ec2864db59c261b4c6c5c6ad02f53626106873b89de0642397c1fb0e4f03140bd472589ea0c5a390c4e7062d1c761728e6e8e17183c6f94479853e11e2384c03d1d210f5e27583d689b3136472343ed80ba0fb2380c2a11c651bfe0a88dcc8deb186422346f18542362a377c2e51d2d1b9e0348e8e8d9b037c36644318c1e10c205ec6130179193e2358df48c4b193c6da412b824604aa0adc60f0c49051e0a3815a825b048c09641278246049a094c12302510bce16e82f286130b7c184417b829205ea0bcc14902f118e630886388c7f184431f463b8c2218ea31bc6110c6d1b963078d888c43183c310430b85be0c2a311c60f0c4518f6308863c8d870c9c749469b8d861a6a346c6c30d191b8e38086fe8d831c0437246718d8219c2368c6f50da11b7e38e86e28daf1c7436b46898e3a1a2236ac7250da91b6639786d8850f1cbc14346dd8e5e1b7a21cc73b08711afe39086be87671c9c1d9466f8e4e19ba333c7270ccd121638584848db71c2424244398dde10e236cc6f108710ece37383b286b71b741ad46bf8db60d6a337c6d906b50a1e35f8286800b19bc00246678cce0012338c6710009395e02b8e569d3301847304e4980ba3922136c32304d938be0a78e2e9bdb185c6f6402b896600aa709c05d1c2518c630986308cdb1854336467380d619ca6f4c4e91bd1170e30b85c2838b054c0e246438c2a190a322c6150c8906460a88190831f05440c74175829e05d20b9c14f02e505c60a78170831b05440c645238c32148a317c6130c5d18b6309862c862f0b9c18b424f82aa093a319c6130c65) (ReplayFast.packedGroup 6 0x4ac63886949c5305fc7144f3188a63cc27a8c2cb019e04ea7a6cf4d0946185c1238d849e9f09146374f4d830615c46cd4f4b8ca219b27a4c6651b713d1e233844f08e52f065e084469e8b04247554d8184860ab46c38d8104b105ce1ae8d7f0aa2368c0f884c9008e17440b94f4388e637bc31d4059858a01627a0c2cf0c853cfe2b980b89e7b0a5c145815d03dd31be10c821d011e31ba79dc2ad0e62096a79cc45502593cde096869b0e6e188a79ac0671c3d3cce2a886309e6302740964f2f84b23cb60768e169e570b3c09d4f2980c606740414f2789863c4a720c4d5004e12ac20d8e411cb13c9622d835d1bb137760308ddc96f7108c210841b16f53c8e1fc85f49e43189c78fc47d0cb5369625c8da49b6b01746da4da58066369226cc05d09b1385600a8e149c030e6c2a94da585de36947004f0f86863c3a6dac4e11b693c7625582ee86670ccc7874f1b86663c2a6ddcdbb0c453c2e1bc8dd49d9b00fc26381eb02e1169e2d384bb0aad144626085b3034a14424edc0530d8a380c18348bd917a276c04d895492531154151862291b701b476643ed86460fb2262c4c500760d1478548af925222bc05088da917b228c46380a111793c6602183e49e2f02844694559808a156278ac05306113c4e28c8e0c9e230b9417383529e1f13147854f0d898a0d04785c37906053c2620783de8d431aac368830a85e7380417986a09e0f00ec01b83de8d930fe413a42f38d920bca782c2e7073102f622e82b101793c0e050812c9e030bac17384089dff054c0a882169dfb040c083801e9df70ed421383de9df3070410e4ef78a8214dc2514ef58b92173c2514ef388ce11a45b64ef1889e3b82777c44f1dc236b42394eeb889e3b84772cdad08e91c0e23b80d703a71a3438140ad815a04ca0e7c1d304fe073a76ec22b1db93b8e05f83989dc30a7c04d812c9dbf0b0416786629dbb05fc10d4ed9856e18ba76bc451068e056a705c4651c15087e2c2821b843e0a4c10d4431889619d42184ed182fe09da765c575059a19120c7c4f3031d3b1e0dc87009d8b0aac6d94eb380ce063274ece730e4a09ca71dc365012931c60738c708927124c71d4e9188a2188a73cc371086a11ba72bc64104e539160dc81d082b714cc228815a9c170adc6d94ddb88a210c26b7c181003d35b631381f09acf06247144ced8a8614e4251473b88d633b238cc71b0b1a10d439d87188cab0ad432a4d5982ba09626a8c5610c79350e121825c896b0614138436b896a0daa32ac4590ca934be277818e9a2735e431e4d0384921d0e1dc80e48cab19543a14ced8bb618ea66ec2a308aa14943114cd182ba328c65fc62703dd328e0ae825a98f30ed42044c718b8a0972637c067003d31662b0871a8e87151c6d9471b8e3618f239dc6dd06e11cc614b81ee8e130a4c0f746ed8a66273a366c3c1088d19fe33f836c8d8319dc398467f8dbe1a5a33ec6ed0e8512d63608734868f1ccc36f8370867f07b40df855282b3130c2ea84990aa501660bf8216809f013c02c805d00b631ba02cc04f18f20164638404f809e01440298cdc81bf0cfc748405780ce3b12010c0571946044c0108cec80f3166c2884021826a0082026c4cd06821bba011c0670e7500860ac8057194633440268d511a86009c06f80790cfa380c0108d1300460e341a340df81be1c246ac40df99a2015c65180d1197e19fc69781d7025e00f40ac8d511a86009c62c847f028a0b0416a829d01be1b3407d8d6f04a212d472c82091a0505666a88d430046015c651831f02b1354633f870907a2356266dc6bd0d5e0742384c057023e328a33fc0571dc2328a2cec03f02e10d1e7098d5084d706446c3819282f7010c265825702e500860108d2e818b071414e4021804613bc66880c51ace39140cf859d00da35440bd80210cfe1a7c3968057194612942608d03004a051a0bdc05719460c6418f8e0b0a2103160118cd100ae328c0628021064a05661c68d508043008c10684ef00ae328c62c8021197e16847688ced00d2372413582650232079466d823b03ae376a062c023041a13bc02b8ca319a2013433e8e0302b2340c0cb80c482b3015c65180250cfe1a7c25b8d6f0d52336c1e98ed6818b06440368d51064a39da011c0231a263b740ac8cd08047015c6518d6d00a203140118cbf02f63b8a0acc1591ace3b4467680c5004632fc6b680571946008433e8e031cae354430584f50ce63562010c021009a39e2062c0c50e1233b2062c023197e05646b3805719460c946a8832d1ab20d1c6b6867309ea0e3c6898cd100a207ec04580c51d8d1c260ac8d6700ae328c1968d590656350c0868e9c868f015c65180d11db1008e0ac8d6700ae328c0118325065a0cac6a88d591a860d1c24383d10ce63b2a09bc69f028d008e0ac8d67026e340c2568eb3004635447688ced0e120d1c6a18edb84123962384c48700ae328c3398ed6826f015c6518ee11a5e31640f081d70e1209541288ed1053a04dc6764ec783f63b1a759c0231aa2015c6518025004e340c6a184cd068f0ccc37740238046010401f803d1a86340c66d8d6d02b2359c02b8ca300a6134c76d81591ace12ac3508eb28047015c65180531ada05646b38edd19a2136472b8d130d9e1a7c0118d2f068e340c2568146868f05646b381e1032e05c426586071add))) (q (q (ReplayFast.packedGroup 6 0x42408282ad04863f7c16d87cf0f9a25645188c710e7a40f451d86150ca23dec14e8fd9145605ac2a78e17007a07c281bc4e50c8d398e1568e631cc201fc0b4825920170a5c0f64e7d82ba0ab401b8035201536060b584bd04b51a3e14e84450129080e81b868f1cfa36041018f4ca07f13cc0338190840727b41198a3702ee0ab416c813d12b2080c51d8f410172372c0118f2a8407090c15d856118e21cf435c8d51040611ac05f8f45146140de3478d81205d369627285f28d1f39f41198d811e9a40dc121827304e203f4082810102120b6409e868e87b30f64251468f855a090c7ef81c70f9e1f344f68a3112b2106c5158c7106ce1cf4347903d147618547bd829d1fb205ac70b80e704b6011409083d31a7e01dc6d28cfea07b0aec39d503b8bfe0fd2515c2a3024a3e2c6cb8a2a84a3094414e503986aa0dc281bcd811415401e1568061200e01fa81ac27509e60644033813aa067041480ac101202a0512803c169200d40be0c68eb31f6d40561568f2d1c2e007c14e80a5088a04d404a4f2d855a05a407982589cfb285c6c0d015045e08c45b78ac310a605741568d8116e619842b08b2b048606140c382591fbe161c62f81451e5a0a726c0c22f033a08c430a80570486360465186651e8202e46fc8e7d16ce0f4c20d8ce90226327280ac22f10a608c40ae82ad205e090c1388ca3096a0964332810102122d9c1e9841b18960a7480a8144a03f02ac80f5005a00a40c6030810aa05f08bc595502d806a07b2815c0cf042d18fe13985d70c7d3a260308e88a053002c0854f4d9e9a28e2813c1bb1b82196a80fc2ad025e02947d282589e9b05745b8822f112e224c15682c105b62d241218ca31fbe407c32d8f4d035606d40c3850720493d3644988971e9a196a80fc893112e0b0415682431fbe0574651822f203e06ac0da8187097a40962e584a2a04732b464080d1198d407e15682430c2a0a7444b84b502ba096401b901ea0433494690858b1a453d3612184b502ba0ab412c80370102142c0d681871e9a407e0788e169e9b07bc14e861719d914e67ad85391e9940760da81ad2037018c70f4ec380c63b0a80cc0cf06e53b6e0198eda896b041425a501788d6354280ac0f31c2d3dae2318f6aa0270b2c6c24f5b8a863d6a808c227037637061658dc0a01f02ac0f6500d821209d2805cd8f052e09627bec45f1ef9402602f813a9f3f360c34a80e71f3d401e01b825880af0b3c02b5005848a037412c50039e623b845424dc18aee3702800c6390c02163a7ffccb901a2332a7fec15d046207c26f5c5811bd53fee26382609ff3096414e8157036e072a7fbc6331dea070c7d34ff58a3e3e027f9cd8d01113fc60b182589fdf149431381cd02ae096a37fc2cd0b0208642798f7e80af1bfc02b8f7e9fdb189c12f4feb8ae619127f4c5450c613f9e5a38f6513393d3e14882971e9d10ee21d844107093f960ab825e9fc705547d24a2b946e3a445154fe1812e3cda7d5c5851f553f7e30c81bf05393f7602f80829fb714b40dc81cc9f4702c47d14fd9855a0a7412c81691c2d3f5e2e28ca29fab29247b3897c9f7303347dc4fd388aa188a7e8c2451b091bce22a82a31f9604aa065c0cb0de53f3e2f682749f9b03cc0564fcb9b2e1a527e4c6b30d2d3f1e22f8d8c9f8b07d42d581ec9f8701a40c84fc181da03cc00f4e23803e03cc0b68258894b0abc71142f7855a0a5c12881ec84130c642448d9d094a131c17b82089f7f174c2514fbd81ee05127ddc45b1b193ee6063801e8dff065437f80671e55015e02b86ff1f6f01a409d4fb5836e0a727d9c297051a37927d8c297051a096a7d7c0cb1f5e04ea782c2e91e093ebe10e821b052e0a347d6c6e704b93bb612d825d008605c2104ccfb1a363bb401982089f570b347bf81bb019e3d446e38dcb04413ea615680f708be04cc0f5825e9f4f0d8c2914fa5848a007a7d1c46302653e8614e835f088d3b3676682609f3f17141304f7b8bd63dea7cec1c1003d06060c080cb04353e6e10c8f9504390d8615782431f2d0d7e1af836103893e660e082209f2f0b3430a85eb0bca37966c98de505391b2e01f86ca9f2b019c0c94f93848a03b43a14f91848e0a7217cc2f90ba6133a7c7c48b090e17da7b0cf6104c13e3603486fe9f1728ac79889589f13363470b4f87802e042a7c2c5bd09453e0e02f8f2a9e5b03cc7964f81812607127bfc2cf0c8d3df607b81329ef71794251456f8a6615ba7bcc09f01ad3dde0df8ee89eeb1a5407385c507c53dce3458f309ee30b1c14e4f6f8462057479e82589ae300fc6b84f6d855a05741188f3d04c13dae15680f7016204ca748c52b1d213da60e080589ecf11547704f658dca11546cb8ee09ec703dc12f4f61852e07d27afc52d1a6115be04f81d08ad315a42b784a29ebb05740da4f5b855a089c0b581bb03dd15ae2b585710945316615d8c589be318446f84e41863a390274dc34f1d35354615d8d50860f014c1834ca3855a328a28ac03d0a290ece17183b28d7f0b8435f435b85c20d6a337c2e10cdd3d6614f8f029e730a8c79c4eed80663bb20adc2a102b53b661fe86a29d1b011c7464ea988ca3b621a4c3491d511c9603687249c5f011c7174e87858619b474386429eaf112c23a4f0388a63c0a7aac48307593d4e07a813298e30a8c22a868b1af6) (ReplayFast.packedGroup 6 0x111c5c783c108360b64663810f026a3382335c68901ad17765cb88951122026c14f81b9054a0b0430a80bf0186030409d80fd16f60b646e986af0d6a1ba434c867b1dc23d640938449085a10bc5c380eb01d20d74792866b088e2e3c36783c1078a106c1fa83f31a2e177418380da9ba707442978b8706ba116c22383c91ff22e6e1218b4896f70b0415286151b26225c05c8f410af215fc2dc8fbe94fb034c10a8fed0e57023c54b8dd3152a023c15186150b8a1a5439987350cf21a6479c9003012e0d7422d8447078a0e141cd852514fa18e627f8590842b0b0410a80d38b8a023c0698639139625b44e68e6313920a84296861f0e6619e42c646399f4e034c16086390372026c3958b9b172e0aec2b08b7b04021adc7f34b7b8e562e6c7d380d3172e158416086390136023c05f813b0cb638c41ae845b16f62d247a28b8f07ae106c2ed8d6118ca1b325bdcc5f14563c941cd8de316f63572718cb97001212245c3852f19811cae1608fa701a63fb431cc5c5011e2a5c3f787ed1ba62a6454a82a30576158434a872b0e6a35e434c90170c72400c54685d71e4a174c2e582990c32196c2518c5f09de09cc53440d39f4e034c4e585c5011e38c44b65007885a18f2718c1b902b615be1cf89b882b70a840ad8e310add3fb62e28fca81a7034c11a8fed0b8a3f2c51c4fff821204ea069cfa71fda026c14f85c51f962e6c15d8fff017e034c7ac839f170d07f627885f281a706e434986970d6e1a2435981fd01a6072c0bb807102ae06ac51c4fff8b8a3f2c1cf8b871eb21a4c5a48d791e8a1cec5c74fed811e2a5c6e982a3011e171434a87350d320e7c8014b4b85762d2a7f3c68501ad3f2e7e58f669fc30b0c32882da9fb33f240e54fa78b8a023c7d34fb79fce29a27d3cadb12fa3f2c7ea4f9f858608527cdca970136272a7cac443087e0f7a10ac6511fd5023e04782ad042a11947ca8fa90c653e562e8808e9f13138c81b4215842a05127c1cffd1e9b00f470d4f3b8376088c0f747198576158438c4e7d80a205f270fcdaf073134b608281011f111c7e18684088d1b1a3438f85909993184c7a080b909d63fca10ac08f055a0854117815d19920afc0dd82db19a2363c0f782470a9a1544313825f1bf6395410e821700363c4a664c08f042a332412185d11945332604782ad042a08bc16082db02ba184c6c98e7d0a9a14f42a8862719463ec412f82471b1e00f472a80110036128c6648e1f09d206d4040834d1a5939f60478215045e05742e88f3a999306b40d5850501011c2638482da87b33adc804807e842b023c30983d91b0e0852636c0fd1ea1085604783d9057e08943098d8502aa31b4664821509de3edc0c94cc9855a0afc11282db0c263f440dd83731f3612546644d2b855a05a48074cc9819605a40f681ef015e37ec7f64cb3855a05a481643d9811e0f64642c64d01790f660478f4d0cae0b0416c8a3b13da0aec51b85610f9e023c30982ad1416090c14e8fdf036e0f6464281771e6e39f40ff8d2b0d761d043008638990b0ab4121829d04e638f409a8101021204147ec83d71c2e3214664803d01a232ca1ecc24307b2401c71e4f4d817a023a79bc4ef0b0d3cbe32286430af23dea761c2ad0b9e15343164e7d89d240d2731c9c90ac225f2710c09d0251371605280948dff0a8c79845398546360a047c539011e0b1c59545398582023a135cced1f4e128a047c26b0a72023c37f817f142d1bfe1358b2a8a73023c0dd902b04d6023c1118a168707033c110426b855a023c11282db1c4205440dd8f4d027a09ac0ae838303de1e8c29c8dc50cb509ae156808f044a0b6c71090270376185437f8d8704d63e540348f2a9c7b090c1384e21811e0894636c1bb20550be60308f8284070a8c7cf41918546115479b4111822231b20c2cfff190d023e10182ad011e214c4278e3d032205747108243030a09640a280f305f1388604782031c7a06440ae8e211d8506468178fe10486213c429819109e6405413a4e3d811e2cac1218271109e214c8194e219cfa213c42981451c7a0be60ae82ad05f136067dc813a85f3407c6c782971e5d023e7a68203055a398c1c1815d011e054409e87a31c42090c0c38ca31fbe0be40da8d8120490be6156838302a2057412182591946061c0c281a11cfa020417c813b07a609bc69642f9855a090c7ef813d0f4604d413a85b90946130c17c4e2182ba3884761c1b509d23f846e44e219b6e05740a882ad00c63b0c73e8dc90102121c2488e2114560e8c2a98e1a9c4339f43d1815d055a388412c87a3208703c47dc4e21852e09147108d8ea08310f41cc50358a1e36061568d809fc3019c7db4e63811e40bc1219035011e0ab4817824311b601a409a81010322125427787cd1fb20a7407c8e1694570d741cc47cd888a0e621ecc0631cc50e0e0ae82ad05460e0c65182590b8a039c34a8d971b050e0e22a82a3052e3cf46c785251fc1023e10187cd02ba06ac73e81ad055a0b6c09e8a2b011e328c12c8fdf097a0e0c00a801300be3cac2e5865b0a06128a1c1c4bd055a080c0478fdf0102142c282865b0c2a364c1ec408f82aa0a5c14c82451e7a363c2d1865b1e56017c0478e19003e0e0c6c64a2b840605740d58e7d035a01841a7808087b3172c1ec47cd93da282c1018f4d048609c4139813d0202)) (q (ReplayFast.packedGroup 6 0x1e8c32d86150c820a74108c21104e51e8e2b880dd0486201c04982bf054a0b6c047865b0c2a072c7bf897d04ba096c4ef8faf00861e8c41a497d8486024c2e2897d1f9614b43d189c11f2e106c38d84c307a6348a4efc25d04b6010c04d86b905362ef4716821c8ae3201c2b880dd81ba2d224cec57d0b06128a06ec0dd011e3eda06ecb49012615dc4038a31133a024c06e80bf13bd28c640385c51f9626724efc45508f1201e049808f100e29f451889de951b04143564a7d81260a94047896d152e201c1218c710e7a3f8453e8a989477033c7a8819300d2085a518c2bf048605fc1398e29054a0b6c32d86410f9f04d410d4571854a024c15f82db0ca2090c542825d04b6010c0a78a8d0abe15c43e784b502fe38a41398135021201642f8829b093e20d23e7c24314761f3c4ac8c7101e21cf4065864f1ffe28c2546c24314921f3c07880cb04363be40c4801e950b171438b817f1c52292413981091d5929f63678e29149204242af864f1519292671489cd826a3b7241ac2bf054a364c12e829d01e23e7206ec2bf054a3bfc10e8ef9052e3ec412e80431416060441a801f01ba04ea4e4c6171f2126e601e803f04bd25f65cb8fcb13911c5e38b8a388327087410b84ef032522463a1896d013a2a12402c0bf1ffd1fbe2328e0b1992146405c4743813638923a0c2af05f203cc01a813285f30be4040472b88c60abc7e647179f962562252c41b16cd072e16781091f9d056e1da83e507c2109c1c040938126056c25281ca8cfb19f41f846538776111a312c2af01e63fc20e5c1cb1655129612185d10949056e312815b012604f433246258e2e056c312872b02b61c5c328874103721c042c4839f0ca51d060478a748e57056c38b86511585167638d859d04b11c5e049815b027a197a0adc093055e056c30a871708ca382c16780b91b261464664471b84b2132c12e471782b6023c0e580930e2e02e411d8a750e36367426184c71ec51c6e5b88f5f16dd1c5e79f815b817a056a378c3650731187e14c83c682b7024c0e5815b094a090c595456f80d6042a0adc1cb16e6072c5b8808f039615bc53a815b04762dbc296861f098634c20adc5c50372056c1cf8b5e8d773ee412287428c3f14b42b08d311b3a34ca25ac2c7096915be0e58ac2842b090c7b841cb827a024a093c25b098e3bb2069c1ad036a018c6e44093828a049c4be808f12da072c158861301a6187c32b864d139227342b786330126027c4dc852512fa3c944e0846b18b1024e160809304862672049c52512fa25b412d829d02ae14740e281cf01261abc6bc82148adf112423089b9013e14bc38c454585820b6a219c4610865049e09381448867151431941278246072c15880d30ade1aec30f864d0de20a7c04d81b9024e2014120824316961af4308843317323b8434b86b31c8a1494297863308c22e22378c1cb0c3e1934047856f0d760ac430980d3152a2a6438b86330a4a1bc4542853b0a4a0b042b082bb14d2090c14e81c501263ffc546846b0e351bc622986f08e2f11840048a85013a0b64304ccb50c0e18241d68caf069632b2378c09d0e311aee0e5808f1492034c158809b0c260b0435c824315711ae67da88048cd7184c792461f817a072a2b7c1cb06bf195c05e41cb828a072c4e5808f12da0a844be81b901a60a942b789c90a5a1ae430a82c30e0226e4335824304b6097414e815700860d7c7ed86af0d661ba439986230c3e1124216842f1f420f1c1da89c108361aec0498e2d038a14741c246bb9e5603f481d46b992da272c4e4852d054206e44e682bb0ac20b0437882010d721aec6bd8741200e188a378c561017e1bc46bc9017133a3ffc4e046f18a5a1c5c2c6467b821238f22b7c1cb12fa023c4b681b913961c042b7466b933a072e0a280d3011e0a9433581cb0cd619ec15280d30e56026c0dc86f104862012395c455054619ec33582a501a6023c54a889104860af412d825d0086039c3f78d8315321a6c30a87370e552246047867b1f6d1cae7488623053a2a14292835f08b60f1c1c28091016519ee33582a501a6023c39581cb952e3e6c0dc8b9b1009049e14f86930d5e049c33d81ca900b0a7c12d825d02ae039c402472b8cd60a9409180d30c1e0a8c448809b03723d9c34986970d66072c0ab825b04820a4412186bd169619447f082350e55224633582a501a6023c4038243057a096c12e80430fde2a647f0823513bd1fbe15180e71b061a4c6bc808f0fda1fbc15d873b151a410c7ff4807811e29a2378c1b901363d9c34b86b30de22d1a402cfd9024d1cae091860f05461b3c04d81b91ece1a4c34b86b30396055c12d82410d7a3fac5a546cf811e277a33dc0e71fc919ae15280d3011e2b6c402880714923f54150809b0d261a5c6bc86b30cd60b0433d865115ba2ae4121825b04ba055c02180f103960a0c39d8ad30212360233dc2c1054a0b6c11a89ec8cd72b6c5248f6515b1034e0a285d101a51776121900c842b405c4ce8f451381034e2e2808f1f4e034c10a85dd139625b40dc815b137225b44e589c90a5a06e415082a50c2a17141ae861f0e661acc3788fdb012e055c2e985cb08b63c9422383c9078a09641c282430aaa367424885f71efd17767d3821501a61cac53e809b0bba0a7c30a8b7b0cd61a5c7708f59024e11245c3835d1e4a) (ReplayFast.packedGroup 6 0x2bc0f846bd8d261a5c6bc867920010e561ca8dd8878b184c230835d088e36346bf855107720f1435a8da28483023c574808f15562c7415d898f16360a8c22a860f0246206c40f8177054e08bc1608743073e2c2479886930d3635e439b873b0c462c442928fff0212031c06682410d7a06dc0f981ef02be02d23a1c177045e0a9c367c65b1d811ad605780a9151a3602357c4870b0d09061208fdf04e209d40c385e719da128c0b0850703e206d41d18e5e82ef05dc51d46098abe08820bbc145011e263c4e586cf02ee1abc114809b0cae023c35a800916322c242978cb10c4e182235ac64d0c26023c2308ae90b7b0d7422380cf04520afc0bf8a751ffe086c2de85830be116e62dc85f28d5f1b3c0bb82ab011e27f41148ec115d118fe114821a8c63171c74343d789ce128a0bbc1450d9e0aac0bb86130582364c32680b91e8213ac2bc845d1fe50f067228fc91e0505de0478a5b011e263c14f86cf055605dc32b8fe90e860b0416d823513da3e2c0dc8a9682ef023c4c78a390d9e023c0bb863105820aac04d829f0c26023c58c8b1d155615840dc82010d261abc7988ee103a22c24224852506ba3c94223863316220f0420d85db1a4a0f5c69342018ac235e435b9017040220145884177811e05dc318cb1d05762aaa0bbc2d901360a7c09182ab0582023c58c8b1d1556158430881b90c62074466d86af0d6a09046bc86b70d3207fc7708177085a18fa318c5250a5e18c45844a978d2e1acc0e8852508ba3b12108c29704212a561dc83b7049d084e1098ff48d9f023c3678b1a950b023c4c746cf811e263c51d808f1ece1a6c39b8ddb0d9e0e7c5844a7d80ee036a53ac229149129a60bb81fe949305fc74a8ed1026a016251dc08f14b528e60478ae8946f1944765426584ca085a518c55f0c9d285e28784bd07c5282e26081f09397023c4fe48979ea2372c2524739854611543458d7b0e71224637f8d971d211ce679c87390c451c5e0dd82cb14751b3e047898f14b63d9458c433d808e0cf2315c22d057e0b6a2e4c4bd0ba9128615f822505b50d8600c800d0169037617582e507b9024e01f803d04b1023e06e82b10c26024c25084650596364c04786cf048612d4714829d0c4a04040e08d8d003d08261658dc2820b28c481480b6811f285c25080dd0562184c049808f0596364c23285c90d9e090c3318d8d06c218cc315813301e603b44488209020a3caa1b0c61308ca363415882cb04861e8c6c985cf1dea0d846f546cf811e2caa315c12f1d99172650b80dd094211941588a370b5218ca2b8c399061a0eb2250c145011f024c06e89cb0126037404784a10ae1049e15881270c65128625082d901791286121885305620afc3d186131b2618ac36785c91c5205fc25046cf8562003c77a868f84ba010c12d462b8486062c71e8273026a13ac10d45c98562090c2e881270d5915c609e8a0b142e0b6406e868f01260afc04785c90ae20a5c12382450d9e18ac38b48919b1a032a38bc2b10c26364c0678217043a3634789854b02ca12ec004825f036a00dc38b46cf856218cc230800911222d1c5348cb10a5e2ce22b8c5c901ba024c15f82b10c26023c12d81650d5a18ac44b857106ba0edc22345c981ba024c15f86270c52172414b82b10c26364c6c686ce8b93037431485cf0b920ac430980930ae3364c0678d8d0ae2379251bc5d101b928c60088007016d285e05e80dc939719346dc48978f46096c0b285569127006c00780b28d9f0ac431985cf0b92267410c81831fed15c64ce85708d5b0ac42e8845d0c651a3e1af80dc840f116c1c2844107c9081670f822081bb024c3568243058a1a3c1038145055e1e8c44b889301ba214c3678615040a0a7471e8273038204047118f7a8d9f024c356824310a60b143478145055e1b3c0bf8e290c4a128613981350212040425046cf8d5a090c3478145011e20d2347c207012603741148a38840f1a3c74080930d5a090c429868f058a03740a286cf02fe38a4115862504e604d408481010cca081c250c9cb0942125c2f849cb939617c424f8f9d1391272e24a84eb1f32007a367c68f0d5a023c121883502891a3e04980dd045a08a409e86cf0d1e28da103c615040e02e2356c6ad165525660678f510b0a39d4380ca2b073639ca053c1c1014e3a3a356c09301ba08a4505468f9eca2562252c0cf0aee086a24cc499092217da06ec9cb01ba2dc2104c01f0196070434740dd81ba272c5188093058a090c157808f14ea1ab430a81cb053a12940db8a170e022dbc332852d017234a469882090855285e12180930aea292450b4853820a359a356c84f10a60b1412182af0cbe307414e8a17038238a431284b50d5905b60b6825e9463272c59542118c8208424efc15302a208624e5c13d01b925f61b18dd8906b0abc7be880781ee16720b8c2590e3605c238bc0cb042e38ec6b746b9898e15522b8c183043503760a28093011e0a9415f82db100e037412185711f36272c41a871714721ae40bf8e290c2e09cc0848e7a8e2f171438b8a8502fe395c32d483581260a9415f80dd048615c44e58897100e0b6c04789df106a2e5c32d81cb1efe2e3c7cb841b0e36130c25e83d3204120d62b88093057e03741528243011e201c4e589df150a0b6a3d1c6191c9d15c606e824301260afc15282db0ae2)))) (q (q (ReplayFast.packedGroup 6 0x31f418e8c7e8deb02dc2368e4f0cbd187e6e183e487ab167c23680b700920e8c727865f058204f416c82a51e0a0e7c00485af07aa0e64220843d088a0d8c1b28b991b2606d430f85d30b96128c5a484212046230a30fc441087a2e640da84451b260d946578f05027638f41ee8fb101f21c7410e89c9042a3bf424385f10842278c2ff8d2687ab01241d1846d016e393c32f82a505820e7c2d78f05027a04ec16c83871ce6187c2e285d30b963a041da8311115e0f5437a8d829d0332bc3928421043606cc6ef89e28c3f0e1c4578dd504be187c12d48af884222ba727c5a90d5938f6220843d07c1344e68986f69a4b372c755818e9a0f36dc7a2872496bf3b844aa895d013e2d7a457c009195a34846408d1720460cac4574cc7843634946408d171a42331c683832b03f627a25a4cb49038a0852716c14f1c59387e232863299c3304c3038c18917b113422788b88e63113422789b282e3002c12280f102e11aee1578f7c809304d409c80cf017e02dc23685af1c9e3384207839f074616a41c784770d5a1be432f868b054a04f421583b5081a01240d981b51eba3a0479a8dd50936090c7c0829d0e621aec3af8f590e911cc63bd8c710fe91aee23b86fd0d121c0c06c8c13182a303c606832506d2219a024c3a308da338405b85a90d5a197c215839f027a0a941c7840f1c9e04d409c80cd018e033c05f8e1f1c7a230c6a688bd0e623a1c35d80f902d201241e7825e9d0f053c0a98fc4809303e40b4804899c311b405b8e4f026a3382727c5ab05b2393a740cb8f1d0206d2398c0b502d21cc40494e8182c61aee82186ba99c310846704d7d877235f2736c44f089622c25cdc2471735398e32f8e578a8e1ab2727c6ad0cbd3916175849f092a17cc2034e3198e21be2711c46908e93536175849f092a17cc2064d3d9c4634f418f8d4c9c5b054c0f74e259c46322c649c31d1925388e192832b1a6d387e7598ebd1dcd381e2818dc89bd712f4260825a9bcb26b45b2809d124d378e6d5862093c7230c4f1846908e61bdc37c8d791af6378c777869513c1378e4a6903d12ad278e4af8a3d1f96278a6e9c4691e853386670811319012e3e0a78b8e9b87375412f4d9d887a2e626cac0f902c601226c1c303001a128a6bec2451d5d35be247849d0ab5359e6e5821a99b707c40f78e1b052e024a5cccdd51731335604980b49993174c12d4caf889a113c22589bc9737172c6f64b9987be095c1ee46cd87961b3245ec703117a027404f894a972f1a2c0964b8f82a206aa5c4c68b1eb12e1e30a82431d712df609a80e4816f02dc3288b7b88da05125b8c09d12cd2d2e1da8dd9070e10223acc44d08962d8a378c2af1b263e9414e40b7855e15cc30a846d059e3dfc6c980b70eb22d2c07b845f1f46363435d8f2b0de23e3c5b883a3060639cc1ef8b7388820e625b8c3a308552dbe640811919a91aee09a86ba969702dc1578615059e364c2b98f7f048617942f5829d1fbe0abc07b8f7d08be076c6c68fbf04c1225e37184768eb32ba405b4741883e0cbe03b832e816f0abc30a82cf1b2615cc05b8243053a1d640678f5103823c143a08a8c8eb30abc30a82cf016e090c2b98f7f1b261924328839f0eb21d045a588971e552d2e09a8f931f71225e546836507320e8c73947418c4a20d2079c46707e102de2b98f7f055e18541678d93169625640678f511e0a02dc7a880cf0ae63dfc157800b000e03cc08583a3080a0e6421e85b50b5e04cc3a08897007e06d25a5c39f169502de3788b67016e3df2378c4050de23bf25b3c0111f0d2d2e328864916952d7e29982a11dad1d6642f88010fc62124763875896972acc597890d164e3b1c53143c1814214bc1e04b2b965604ea5a4c18b0b06086a542c2a30d1635ec79c8fd3012e2a125a3cd511b2a3a4259cc4cb0ba92cae134829c8fdf0b3c30a82b71b261fba58dc3251be909a61348b1a963b36347c28446963703842dfc5bf049d2c6622e83dc96130acc7d14ae988be0acc0558f5295bb07ec6854adb82123d4256cc1e704752b4e22f8dd8958713c47034ab982fe08ac25240d3890e131c069417782ee04f40478af495570ad47994a99856a0a7251cc1610359272e1648a970af2191a35ac2cf0c2a364c4e58db282ef05dc0a242018376089410441778d6a08040bb845d054e0b0c30a8d930c9a3b144e5c53d19911ad64e586b514712a1629281f08d6b1ad45424a9789463dec2bf86468d6b08041618177054e08bc76086510c2a023c6c98b1b103e2c64151845511222c2422d86b5052e06fc54b84b5153202bc0f885250a9e3dec7bf855f1af92a660de845b0c2a007c1dc8e6c8d6b023c4488b09103e0a9c16186151b260a7412586b50a7e153c2518f7b0afe3dfa35ac2c3054e185414e8249011e207c6c986b503e522461518890952f06fc14b861502c2057c7bd8d2d04e917062e083bb049d080610089ca94b7088c0bf82c51b35170e19d8080877b0ef42e146bd96fa02744e0420184021af40bb4a3b854e151c32b898f88ba36ca35ec08f0d7a2ba2402c55f0c6d1af611181bb019e0162342c14f02a206b2120c391027508060a2808f13fa05dc0478241131e2ba4153822f0582184c6c98ec10cae023c58e8aab1632158415d83c51612114c04e86bd1e62388413f811904021a1406d474382be) (q (ReplayFast.packedGroup 6 0x2edc5dd83fd1d5a2ed25f4c31d00ba38e20f1c5ad03c52c6e255832b1ca116ae5ed81a309f206cc02786170c2618540a7860b0c02181c5f484cb1672095c7ca85ab16362f3c1958e510d8a1a9460283fd0be213442788e7d17f9301608c8bdc979f1864222843f185630841738ac28b5712ac2538c31184e16ac0f14b1b834613e40d9860b0c0e2fa430b86131672095c58d8119179d2fa63098615188e318c2da8f1e97b72fa45ed8c051b4b182c604c607188d30161ed8bf1823e04645eb4bdb97d20f3c1e8860702322f6a5f4cbe9079e068c3038bb697d3068c5f0c60b175d1ae63008bb88bf704745d1440b823e2ffa177c4f10be1016e1b482ee809f016c0d2804f081613dc300804e83c7186430981e2881706940d1860117610c2630c86130b12162c5d981e383c61ae20fec38d1769013e02d81a505320a5413881a30c2e1854027830903fa2ee2184c40b09e20c22205c2e70c32185c30a814f0946132c27b8be10bf60fe42054be18c0e3182205c6170c2a110c2f9840a89ef044c5f6404f85320a5413881a3009e13da5d2c3250656308227bc6170c2a13dc2f98bb889ef044c30b86150be62fc2027c1a3009e2e9c0898be0809f068c02784eb17720c260898bf0809f068c027805b034a0a6414a827109ee13440d281a3088605f435586d1180a0fa4204830917d2044c5d6430983460c245d2832517da3b3408783d117b12e960d18bb1174a0c740878bab07a22e8a602c6150be913760898bb087db31041928bae80b70a6414a82710346110c0d98bd509ba134428184e309ce103402d8bb918122fc461e83ed18922fac632405b809e0a5414c8271181e0a6c14a82190c2a016c5f08c0507de2af45a285611681016e72686ab0da2016c5f14abd956e176c55e4c1998620c7c5dd44dd829e0a6414a8271034606cc2608bd50c32185c77684a30366137422182e7081a0a6414a82711b4a306473f8bb9187a0c7c6154e7f8c2a20ca6d2c299052a09c42858beb08860b9c206861518ca20ce41e85db10652fae30986151e3d137614c829504e2110c173840d09ba2ff45ff8c0907d620ca26ec2e717ce110c2068da517e22fac26e8be89b4b185441e88330bb62ee408a8c4898330a6414a827110612f9e5f38baf18660c7c6114be797ce2eac1918c2097cf0c6c1948bac97ab185c30a8da48347185c14a86150532066460c81a31dfe09c473f81fd17aa0a6414a82710c2a110c20485f497ab09e45ea83d1079e181c5ed810f17dd2f465e8810f17c52f565ea831d17ce181c614810f18770f4c5e94bd597d2043c5ea860707a630ea73fceff0346306473f8edd1e86180461e831d18553d0e1e8860117e2043c5ee4edd9dba3cce3058c329e4318046324eff80723bfc60c4edd86423b7277fc3191bfd068e0d381a3182539fe0328c19063239fa60cc1a3034e304c60c81a303323bfc5fc4f038c02306a77fc6a50c02306c3058c1104f239246074c198346069c3628c130c0e30643058c11079e30342558e5907a600c45e84eed8c32185c0a782e5099a128a76bc6070c163b5a62ec60118b93ba6241865a9daf3b5c76ec60118913b5e1e7860118c13b3661a8c25063e2ec2254c4ab095230a2720c2ab1c81020e03180390332020a75cc52b1aed0c2e18589450a6624c2185c52f0a5a24ca02dc05b07de0c2a132c29704c93ace2b08df09d570a842968d769baf0d746eb42f389720bca74ece9d1d56325a757c0371bfd3aae69d83291a9d3a7674e8c9d063e34fa74ec31b06463242365c1e10d9538462708e109d2b00cc25b4e8788b60e12740c45707b939b6220843d07b91c2615387089cc70aac3164e4f884211da720c6590c5d3886156815d1ec1370e22a846f1b561a526ddc247133a3d3a45ec58d0cf21bf22dec44f0b7a22b2318c41d08ed16f622787450e9222f473684490556152c2de88bb0c9a3b14318862e8b7b22f42de866b1cd9367615586571fd116f622788bd116618d43098e6d085a11241cf88b71b3a354445388ab0b7a228a6cec4130b9b37bc23b453b8a763ba22a5c54b0b9a18ca6cac467082611ca692d03f1a49345615d8dd287ab0f5419583251a29360e2298e20877b16a4790405380a63902017c02f096d093612683bc98df277c6374cd1855a33426bbc44d1b75349e0358e9c9a3b03e412c4d1388d2344c2394b5f87f62d7a68ccd7b19b70a843104cc7889a113c3d741f782a207da649cf5914c5320e1e7825c98ff365c6ed4c7d98e23ce414b8d7697332a7c37f897296bf01ac18b4b4989ea128a4f1c3e107be174c020830293af372c20340498b3e01221eacd19063e3472135c4a3037e09aa024c04907aa02dc23683a313c6275c1198e6293af0e7c78282ad16920e641b285a91c5a395c32f82c1027604f44eb842b02d23bf25a4ce63058204ec1fd842a93c70e8c024839f07aa02dc2368e570cbe08cc09e85a913ae278c1cc84411b39278e024839f07460f5423680b71cae197c119813d0b52275c6ea85af1eba0dcc6838421198d275e1568cda918734f4457cc8b192632621eac59f07a91bd6220843d0c3d0f56024839f1e0a0f5420783a308da1bd41528657058204ec09e8caf001210ac7a283b507f60e641aa843d088a0d946c98efd08ee03e437c868b0c3e17141e78d9511862d7c4eb471d9906) (ReplayFast.packedGroup 6 0x314c6208001008e186430b814900860ef427982ef1c2a2fb404284dc877b000c0238c01077a3b4c5d843bd8d5613ac62784d91792044c09a8bec829317142fe40318b6a2faa000c00100d6310462886130996138c0188c4d008e05ec6128445051e10fc6098d7117860e140998369145a255430686c10d2900c630a83bd18a9000630a80010956129c0a44001808e00c4387870d1b621a9470184fd000230a43418bb71c9213b4603468389aa0c1a000ce0309c6000c023814f099605ec0008c2b17a61a0c1a6811917551a0e70186190c2e1f1c25184f31c262fea000c0031cb2000473b426d808e111421f844303c609b2018c4fd09aa000c023868302f614042c48beb18622f7c0188e590d8a1a9408c8bbb1c9213b46054683800614042c48beb18c517f621f844307c909b66218d7104d9138e30084e300d6304c2da806b18a916ae1398a048b4b2ecc0f18ba88acb07845e244e38c02138a27ec3ed188d13b601c834d1d2d138e0358c4117d63152042c34d0109134608f8c1080d701ac1a583ed0953110c21f83dc87db011c0bd8f9484db0da45e041a584da1f2a035c003008e184c30a806b034a078c2d983ed1bd228a45138a25143e1584136c52b1b6a300a0d2c0470a2616bc60e406b808e130403c8c17008e3b52001c319000601ac0d2826d1baa2f9c25486b9183112a6035831904da375400181a517ce121635c8c3e80f3138c03c43ed808e111421f81e30d960e1219ec6130c2a16bc32d426d834a0c64023851304da3b3c0d280470632144c03580030b5e1b42136c047088a10fc1368e8d0b4a0e12136c29b051e15242d981f2834b06940358003008e0a3c14c8ecd176230d419e83230b560fb212bcba5175a0c745d541a5800601ac023828f0532095c5d68321063a2ebc0d28baa84af000c023828f05320cac192832d184230cc0d2c5ab067901ae18c8047010d000e18c806b04da000a035c257033601ac61282e7029e10fc30c8445099a2b0c6298485188206942fe8c50834b011c0bd81a4890b095c0cd806b184a0c26023828f067a0a642d5425780d60cb4026c04d0c020b9c0a7843f0c3211142668ac3008e0cf414782990b563122026c6170c2a308c300804d1855052661184a9184e0ef4618400383362ec427e814900d62eac776814f099a014c5d3831909a2095c38886a5000605f20a4c14f00d62eac2668053174e052477684ed176a0b9c21f8619088a2b0c5dc84d1008e0c6478d825717661c4c28b86db0b6e2edc0bd83cf174604745d742579dda13b45da8dd506ce011c74681c7099a066c5d8829b051e3c6c37781f317660c2472d406b829e185c30c82e704ae128c27684d100a601ac195831904da2e9c5da838f174207ec02a8ba90612078c5d985170aca362c38a426d808e1a0a12bc06b064e0cac18c806d8996131c25582dd071e095c025806d00ca2e9c5d78bb3176e2e8426b838d176a145c0fd848504da2ee2242c1490b6e362c242425789960bb421f84431e32121c1c7829503462ebc5af813a8347011c042406b808e066c0358bb106321a0a0cdc14f09820f5a035c32918820c64023829b052a0a6427b806b0ce60fec71984f51a4e0e3c6278c0104422f240fd89e6832f36bc3648724809f167c61f4047808e053c02780530996065c0cd8ce0808f011c0278197181d014e30c861705ce2d22023c04f0336068c0298bb117c2014c0d18047175620c4027819b1762135430b86130c0e2edc5dd8b3904ae2fac5d185891cdd011e0278197051e0a640234831809e066c0d180531762065c1478299063a0c845d58047175d16ae1e88c82808f0f3c1e8825d008d014e029804f032e066c6094053809e014c77684f31dad014e303804f0b56014c4188c4702262fbc3008c6105df0ff41774831809e20c412b80530232044c5eb8bcd1db218045ee48318c2e184c59c45ab8c0e30a408f81191876308a177c6170c2a13cc2f8426d8c2e1854026c4f107f217c2023ce2f008e0a6c147804d1e1a07ca0d2c11b17b1013e0d282ef009e186430b8615029e16ac13682e70946132c6288831080a17c2418c5ff18a509b60d282ef0b563bb460081a3186a3b3413686ab8c2e18542f883e90d5516ae2d582ef034a3004027826d09e230d44188df506320c8c7648c4090630ff4281c11f188109b617781a50b56314c30b86130bfe314459c825702322f620d2c5ab03460a3c14a82990886053c0d284c107ae09b428184e50a0a09cc4188b33080e2fac16d8b24966718545ed8b35166620f62ed8c649063053c26083d71062303c191883d17b7184c30a8ee8907b011c14d828f0532312c1e883cf1e1e3b3c12e81f31c5d20c65f38beb0da3306461f426d829e13041eb81a50b56013c0d186190c2e3bb4251826d181d102e2d78c3e84db09b418f840b18360a6414a82730c2a1b4441e850b106120f63018c0b17d62ffa368c83d0bb61aaa205c26d063e185c30a85f107d20ff420586ab9be63842136c6170c2a2fec270826d185617c41f483fd17ce392471f8f1484db2fec72586ab0da209b46118c310d7316bc5f545ab85de068c5d881a517510f5e30c861705ce0f5a177c04f034613e40d98bdb0b562e9c5d581a317d22eb43058baf07f61ae430b861505dd2fa626b81a3063a18045dc8be90c16391c3038baf0612))) (q (q (ReplayFast.packedGroup 6 0x1faa1dec749009e1dc2042c2bf1c1101e60078319002a020417282e700f2021425483bc8957225c39a43bd85ca0b9c03c83bd010912a62d78e9c810b34f4191832d065234e203cc085095616bc03c84a889570b941738e9c80f30b9c172807906360c8464642f380660bca254c2e705ca22ba248c2e505d62c62042c48d092a0c6404282e505ce38942868c98810b123424a831905ce021418d83270a1a325220ec2e705d6101a042c48d092a0c641728c8b05ce3224190850d191901e66448327192901b63b587710a5a1d32010c7a90f5e126c24687990aa614ac010404f810a01e423f841d00da0b9c241804f063630fa20ec2e905d611ec223440b8e0a12da1dec319092a1234286407980f20de20fec1fd0a71053663f8f5880f30b940a683bd0df21a2c6bd85391e721a5449480e7012e171403c43bd88ee103c1de414d801e049400d80b5010a0c641d6814d0956102c3af8f670fd6107423b86f91af624a429284911ffa1f2a205c085081612a2255c0850d1612a20a6c085029a12a637c863087ab0f5437f414d810a0c6434584a7029a1242253c015001e02020a6c08505ce0b940248d3b19220c946a085b3029912463a886ff10290a1e37c8476829b0b9c1728d1b0b5e01320a5c14b029a0a1a214c57706d7033c782419b844e3a4a0a4c45506d624a2042c085029210a40cd414982920de2242c2a507db090c63843bd85ca0bac6de81a3077905260a483ed073602120a4c1491c9e1be4205c68b1af63ce41b4892886130c2444743ed9c9e1be43458d7b0d2a24a42e28525102a1d7c29c8f39012e039c7b387eb1c421f2a1eac09d0cfd0ef622d80dc8293052403683791e7209b634586f91c9d05260368379010a05241cd875f04da0e8c3b5426d8546115475c8e910a5610d41b54149812e0ef4136809d01360522136c0850c36126c24685a91c010526042839b00da0de40a482e50fd6393c37c826d079a0f2c3e58e21102905260a480e70a721a2c34d86f90e6e11dc34a840f0b8a03720a4c2e505d6052439a86e31e1211da0a4c2e505d6052434a43bd85ca01b41bc8085077a103c1a584771a821be46bd86070d290ef61728d3f00da10841bc406d890611ec03643798ece023c40f43099e020b9c0848e4483c71084239408583c621b4727808505ca1be4136c68b1af63dd429c41fd9b2e24a20f1c08503370b94175845703360f7c0d1c5c501ce1bca0cdc2e505d63a020bdc6151b1905262e283e4810b103c042886702920a8c23b86f90d163cc43ad4085810a11fc436846708d221ac43a816f8c2a3c92042c47f010a21b20a4c47f10d9021617284771b861be42e2868b1af614e479c892901ce025c03cc525040d01b61728c311b1901ae24384910aad01361ea871c808f0a84296844d0c4500b628c86af0aa5000e22c8e40800300040268047000605ec0168bf10bf500060238001068a021a029c60b18a90136016804d009f120c625404d808e00040168e8d009e011c001817b005a00040268dd4809f0a6c147837b06f207cc62586130c2a16d432d404d868a2fc45d740038002000c1a18345005a369401680528007011c0168087009e014c026804700023a34785829b051e133437781f3010e00b40358bbb0b6a000a035c11f1811000e0008eed09d6011c00185a5176a162c512405b8b6a3ba2027c04700023bb4001804e80a7310408f8bb0809b18043058c48805b0c24000c001005a01340298c3500da2ec2029c0470982066c5d6834f00f2052461c404d805a00040268c3500021214619805309ca180c61e40538002014c260805b008e186430b8613029e128c3eb840b0fa614ac1cd87ca80a7000c023804f0a22303a027c2950532139427485aa809b00b40cd85030336000c023829505320cdc27b83fb1a4e2812016c02d009a00040278bad010a3cca027c06d03f90136016804d00a6000461c807109f2000c023806b06a6013c512406b9872013c5f58c3e80a700042c48c3f023e2fac619404d805a014c1c683370006011c14a8299009a19cc0cb82711409014e016838d023e3112026c4f118b900b602d84a70006011c28b84d3034605bc0168c0d17520b740f1811317c6134430a833707f628a43e28e7314421c1c2ef8c1a805b05bc0d184d300b6162c2538003008e184c03581e31b62181c029840f066e289c51285b5009a009c0168f1d0a6615944ec405380b6129c0008003029e140438686a504da30a42658053179e392c5fd426d8006009c78e811f188e132c13641e389a6162c253800303c501ae02d84a7000601ac0f1c70f0a0101ae5d5805b094e000c023843f088636c40168b9f1ae2132c035840f07b905be0d1805b000230846078bad004e134c2c584a70006011c14782991c8e1c3c6d8802d1e3a2efc1b381e10012201c0b741a3800201b40a4834d1e65052601c855f008e11147ee839880db00e4032833b034501ae5d7833700d9016e000805b186e078c607405b8336016c62681e31825016e02d81e300d6078c0188c5a80d7310c30283ed18ad016e1738619088a10fc0a78c15098e2b0c781402d805a016a000c00100d6103c1f6406b8002103c254400180d6181c0004085808e3b4a035c4e300d6314c62080470c2e0a5430a8299010a121c2f885f307fa2fb4138811309da2ec2042c4e300d6) (ReplayFast.packedGroup 6 0x129e1d1839f00da01e430988730fca126c246855b10ce14cc3db420b8cb6316a06ec4691d5621ba036c43f092a1c54036834b0d7216cc10580dc80db138c309849b091a01b41cf855480db01b427182e705ca3054318836705ca30341738c13181e12c4000802109aa2fd460b80330b16367a036c4e30e2a02fc207843f0c2613341bc82e705d20b9403684a70ed60e1461b8c27189a025c18e875a8ed7126c24685ad0aa9129e1cd84e280db1c5427180bf081e10fc30984cd06f20ba41728525070a025c25383a70e0601b2253c4a705d20b94271843f0a4a0e1404b8715017e103c266837905ce03ec3adc7030eb5138e38a861309361234173800f05ca156c3b587b70b66138c11a83a31fba1eea271c7150ed6126c309848d0ab61edc2d984e3069a129a271c0010c2606d427147bb81f6219c3f2853310e516ce1478615099a0b9c2d7834b0b6610ac76081351a991ede60a85b518b51dae24d8613091a156c0d28beb18b51c560108f048ceb19d4311451185361442010c0210b4313341bc459b9b1a0a3c14d800103d9138e3e587d70a661eea266c47f099913663718e4e817708cc2a2404d87a60962010c0210e1a0b9c172859b0b4202ec1d1804d10e902ee05d84d90042167c2cb876b0abe138a05dc0bb0042167c2d082a50a891b461528ec081771364010859f0b2e168438687150176228402786d08e2b157c26c80210b3e165c3b58df1057615dc3fd40bb910a003c00d8e0b0e2a02ec3db87f9014232e23b5c6ef1c161522368c865027a1eda026c4a7009913661cf8020895312a430385ff1ad512a66b986011ad10696254889b0fea14bc440402189b200840d286150cfd13663b586d1034a0084207849b091a1554449879309b20de422b817a8f270ba41728e868ed71dac0d246d1834a1dac36847778eee013c3eb46d1804211fc0a281a50abe0084368879306f21854207867f009e1b2429287d70f3b08bc153800f05d6208c0ae8dd71c351e4e1bc8615081e0bac0a287930f5e1b242958dd70f311e4e3268379081e1b242928e6307963b123b8c64d15551b460d287a9009e226c30a867f00411b2645e84768b4b2e5c37c4511800207ba26cc5110b49107624d848d0aae1ab438741a5804211fc0d2841d06323eec1d6441d834a10741d686d1099611846c6441d834a00842af839b083a136233fc2e905ca0bac1e186cd0cfd10761cd8379081e11dc37b86f91af235ec364813d09661074234863d0f521e643d784fd84fa3a4226cc3790042103c2af84770dee1bf46bc867909b217f40a244d986f2217c26c84690c7a09f442c8eb91091136644e8885041b14ac2c641a586f2125424d858703f200842af848d05ce0054309828f0536000426c8661187e08340a287c70aa6217c62d84a903de3cec3e98d89034913661bc82e705ca136435c84fd0c630c6425380fa89fb0de426c86b905b2184c27e83ad0f8e132a27ec61300020d341cd81b5027a10743bb44d98c26103c24d848d027a0834265839b0aa610743ef85a4841b0b9c61f82e5063213f207dc2571d9900862668021041a0512010c20d00f2008407d849187361e4a07dc02100f2013c07d839b10e503ee010846109b1008610684cd06f2157c2a4802101f6107436384750dee1be46bc868b092204ac0738630892309f431e88290ba21242363c4cd06f211a42338308883b013c2a484b3110211a46f8847504fa1dc47b986f881f7125424d80210b0e0afc10680790abe1e4c3db841d04810086010864d041a00740078631017a03ea1e0c29f078100862668379041a0b9c00782eb00361b1c32082d9080e00843d788811116104c05a8771013a32b2010c4cd06f2152402787a90f3200843ce852b1b2a1be42ff8d7b0c391b1e10684cd06f2126c24685530d8e1ea43d787990a5610846ad46c7841a013c44084cd06f2003c00d80b50ee2027426ec4211979107626683790a921254246801d002a003c23484750dee35e431b85d7083a042c53a807f0a1e3c42259c4dd114108367e384cd06f21dac2fe8079093612542c387c7091a154c17382e500360a3c14d8001027a198462d8c31187e2fdc259885f095207bc0fa820d1caa302c3638bde8fbf000414d828f044a07ba3e3c5fd07361b44437887310ea0a3c14d800108d23aac3f28843044a02c40f64085844a02123c0c781009e20223e2c4710dbf1b7c37e476b8c2a3f1a3b3c0f707c91d7e3b88ef10fe91d2605b8fea8e3b2e2437c4715856a151c4c7470f902a1f7c7ac87848e1b15cc7a58f3f016e203a383c50b01011bbe226844b11011b462318d8c8a93113c225879889e30ba4172854909e11b2e30986c985d20bac22e84468d830adc09946af854a350a355c2b104b91a0e17282eb0ba219fe22e83e48c630b9417583df88ba0f7a2fec61308ca36322fdcf3d194516963cc87af0ef612ac6ed45658486145e15e82708a23013c44087f50a073d64280cdad08ed127e15d8d1281bb363406e8001051e0a6412d849f084e1404408449f8c2a20a424a849f0be220f440c450185ce30fc17284fd802a003c0408c1889ef168405c44f188c602c41c244ed9bde11ba271c5771be20aec40044dd809e1eda26cc6131b1913461128da0899b0e8403c81411085132e439804f0f2512a6254887d0a661fc2254c52b0a5a)) (q (ReplayFast.packedGroup 6 0xa5414c80210c2a03ec514846905d2103c3098a27089a11cc37b8d7900da0a6c14a8d150c6e18244f4406d83ee03ec27c804f000201b40d8819705b228420cbc61503ee03ec27c800100da06c45148613144e0ba4207804f05360a3c0cb81ed13b209e4150852505ce0bbe2408a2285cf11342348674832f065c0fb80fb09f2000403681b10c2a28a43098a2705d2103c0278481025e06745118953150a11342348722833b00f4397419783ee13e407d800105ce01b60fb80fb09f20004147829900be065c0d68e6900d9065e02f82e9009e0a3c21f83e7031b0bc472f813281f7063409a819d03ee13e400082ef036a03ec0c68fc309de0ba402781970f9906360ce81f709f2000417781b501f6013c17481970c32111414a86150532063403383990b3e3cda177c063033a07dc17482ef07ce2f42177c2ef1e05014e029804f05d211f42078001051e184c30a829917d60f3c2d4825b13fe28044ea89fd04f211a41bd843113f103ee02781f705d2065c27c8001051e0a640188beb067a06d41bc80fb08fa16a41e780530bf2096c4ea8279027a0dec0044379801e013c0fb82e9006213e4000833d036a054430c8617051e0a64502818b094633244fb433d809e0ba40cb803117d60a6c30b82950c2a110c23e859f043a021c215818302fe17cc09a840c85e31204742419785321c941fc829509ea2d7c13a8db7032e184c30a82f1045208ac32e42f185360a546e7418d9d7a09d40c642eb84e227ca174c19d03ee182c60842e783620a3c14c806c85cb0b941738a570a562972173c5330a5a2c2a172cb0d14be14bc58f427980022fd45de81c9182907de0fb804f09060cf402742638b4615520fbcc13033b013c309861500b505ee25c8eda80f300dc099405380020a6c14781ed07021442027c04f009b014c5ea8c650bfe180c631804d1895014e0008617051e184c30a829918aa014c3038f211896318c03c85f2809f07dc0bd8c3f09ea013c5dd8113023e2fcc5af8c4a82f7003c0fb81510c32185c0bd8c5509d2128c0ce819f183905ee0278bbb02f607dc1378f2083ef00045fb804f1776009414a86150532302c13982711ce630fc72486a70d3e12dc08f8c6318960ff40a38e53095a31520cec04f051e0a6425f8deb183227da0bdc11317e5013e0278c1c809b000430b828f0c260a6402685c880f3121c0268e2a809f013c04381a918aa01e40bd8c4b064e399c618417b80f2021c0d48c5505e2302c027800117ee0a5414c83e717be1aa434e86a504c62fcc6ff800b007630c418e8c3f04f20fec139810a80f3021c0d48c5505e2302c027800117ee019461f831d064239246188c4b0d4e1a7c35483d117bd013e000828f0532013c605819d1e5200dc036c25913ed013e0278ea318a9013e027800117ee185c14786130c2a0a640368bdf04b21aa434e86a504c6181c5f98c631e420ff471584870be101b61f380651bea30fa027c60b189500862eb85aa803b0a5c1468258801f1684210804f001e1e3c00e806d001e013c3c780210bfa217a010c5c5003a003c4178243009e1e3c1578021089a03dc12c847702ba1be468c87e280db0b94175845f0ecd013e236800f1d69008600787c2803b003c4074015889e10a2007c13d099a0de4007801500420b9c1748399019e1b2c66384b30f02108468a400f8042129c30a817b00f200747dd877700da0a9c007822f1c3605743c2806d009e1e7200ec49b091a0df42a9401b857a3b9a00ac491002a00842eb8f7f05820b9c17584b11bbe20cc1de84070c2619fa00ac0210bae3dfc160807900da0a9c2668495003a0054007801b1b9207dc1178ec10cb6184c2588243042a3b9c65186291a5912c626683790962393c37b8d790ff620a4265c4691aa112c603c8820892301b4010901888530aec759441d8586191a1e6cccb15ba34ca1b5c2bf044a366a03cc4cd06f20dac20e870d027a12cc21083bd00da08cc153802105ce003c17482eb003610a41d18399099604d41cf8079016a10ac2cd840d07960f342eb8d431a2a1fea20ec06d099a0de437784f1198d0ef63c4804f10710dae51d806c861308d476041a583a611c2036c4cd06f2108426683790d7206941b58d9d0a9201b418484710df21a2c1af870e86130de4386846908ce19fc184436b8d7218c435c836b0f0a0ef437e86790df21a2c35c836b0f520694356841d0a4a12421b5c4cd06f2069422783bd0df21a2c1b587510e9a0a7c09580e70d050dae2668379089e0ef437c868b1dc2069401084a70ff212c4010836a877b13341bc81a5004211d423b840f094e1b1a0d2c6b9099a0de40d283bd009e1dec3d484d9808e11e626c8734877b0ef401082e705d21ebc3fa844f1dc611e20d2c4cd06f21c3435c8893096611a4271877b0f5e113423a86f91af606946ed85250f261e6238ac52f1a451ae60368fc68c7f0b640da4631899a0de4227844d05d20b9444985490f5e1ea47278da30dfa149433c84918b2213fc24845b384523b022adc4131ddd138e227804f1dca1d7a258c46908ea1bdc37c8d790d163bc43f88d510fb506963458d7b034a1d7c3d744a78c9a19b2105c17f0c7d0696311892905421dea06ec2bf1b4d01b63098615099a129c036807906f206941cd87e510e6037443a41a58c26185426684a7093612342aa81a50415) (ReplayFast.packedGroup 6 0x54c0aa861505860a7223ec61315310a3e166829c8363184c0d882b51b26165414781b1056a054c0a782cb0a2214ec23e81f50a4a21843ff885709f311a462c447d85960b1c09c853b051e127424b858708fa198c27c8ad90b4b05441e687fc8a7706c415a8153029e151c0fa8e2d0b6a13e670584f88a2311f4427428f83620ad41d342378092023a0d8c47d0c2606c42ca828f073e08dc24e849702a605541d3829d059604e411d858704f214ea147c51108fa3b7c23e8595051d14461cf81b18b2a06c211bc2b7028906c611b85110b4a12740a8814f0be60c2c165823b0362169c2d88e0a8be711f40a2423788fa05142d2823705960c2a288c5a508fa01c42fe8511011e206a288c47d0896144406d86890dfa17cc18582d1059e388c43045118a22027c18582d10fc117f62d285fd0a220c2c16888448bfb11f443c807101b61a2437e8e4e8be716540a245a584f207243e0453b82a20f343de447d827e11f228cc5db198511f62fe85a50f16146427c847d1971146604d809d0fc22aac422447d8b4a1e2c1d288570bfa13e422c847d1b660ad43f0809b198214bc28c447d874a11f415a853a88fb1274247847c8a7717cc2d2878b074a0e74292849d091e155c42282230ffe0e9c29d45f38f8216962fe84f90c26054c0aa82ab0be60b4414e45118b4a14421dfc3bf088d17f632c86130bfa364c158880a8bfb0b1c415453b88a6027429d88568bf3026c3ee45f382a6053c15581ed0391165630985948b93054415382d905a2302c6c945ab858e19ea2d2c09b013a1f9a2d0c2ad0b3705540a781a384b6068c12c410d993a33a40868cd68937008479243a78c2a0b3c6c9428f8616051213ccb8f0d0a072413c883f0a160d4441581c910ae1f8424e848f02a20554163827102120e6c4258557108a106c38a4279971e00340098e6a84c7119436041c9858207241318021027a123c309849d001a006405982790aaa0e9c6b742638fba126c0e4828f0c2612742478155029e0b6c12d825904c6171407380f70b3609e43f986f30ef1126e0e4828f0c261a143ea8155029e096c12c85c501ce03dc3798774839315ac0e442a9868a0d341f141c99b26072415287dc8393364c16b82a90936166c65c814f039233ea2cdc00d003202ca24dcd930b360a9424d8b8f0f7d126e24d849d091e155400680130e0e1a122cdc2d71a6116662a882b51c591656160856b8556364a2b4c49d091e054c0a783610aa607d22acc5531c5914ee38c88608a471eac29687788a2f05440aa85168a330e7442245118ef2027c3ca44f9801a00640598aab06c111f61ce855686ff05440a781b10ee90c2e30982b71b250bde2f68e7485d31ee404d8774851314dc3228289052636cc21e8522833b15d4323412f813e02744b9406786162374471852b11c9003e0ce82bf03760a946c98d8500ce04bc007419384fa1692097c2bf054a04bc03381eb04be06ec4e484c3019e032610e82e9042d003e6ba816b007e003a033c19d1b0e0afc6c281bb054a363c0f6816900ce11f4064819285df023c4954067854a06ec0f682bf033a3a4c26389c91b260f3c1b9806706d504be0dd819d054a0afc09782f7053904be15f81bb025e35d4152819d04a104be15f819d1b0e06ec1528d93007a3f4417782db0b2a04bc241837f016a37ec0c9858509f2196a0cec2a50532000412c82bf053606740f6809305b6184c30a80f10a22050432d419d82820a9414c800104b20a6c3098615057e0b6c28c819d043a167c32d4519854a184c30a82bf05b6196c15282990002096407c82a50532000412c80f1057e0a9416d829b0a7615242ca82790a31152610e89df019514ee15282990002332228cc0010c32185c04481970b3206b43dc451180020a6c28881ed0b2a0bba05ac011000e02d227cc15d03763cec6c78cd10a9a189c4dc800e8387070c29d44f5827a2cb2278c5d11f521ab2277c1d301b10146028864289c717a42f1804e89af10547a344cda062002c6ff40ad856e119407a80ac8973149481c44b38a4a1ab2258c3e10ab20f72256c3b51c69128e2bf8579009d07a60ee81e90539126e006801300fd12560bb8762892317440ad86ac80a313ac6d9851900a112362fb8b870be1003e0078dba84d7003c135447d801e3f8a21fc00f0de10fee0078fc087f3003c54643e7801e2a5a1e8c00f13950f3e007899c877b003c2b44381801e36021bdc00f1e5d0de60078fb88197003c065433d801e3eca178c00f1ef50bbe0078c6e85d3003c7894257801e3c9a0fbc00f19d9065e007856a831b003c77e417d801e3bda09bc00f1de903be00780ee81f7003c70b4089801e3832029c00f1bed01460078088809f003c251401f801e007a018c4d700a205f42568025026e1a9a010c2e9009e00c414c8615052a0ba407d818d032e00840fb84f9000206b4043805304ad065e73982711e45063602782e903ee06340188601000203ec0fb84f9035a021c0108bb9064a0e3c61e418d85d2013c01880fb05d207dc27c804f00020a6c14a81ad042e2fac781818d17f22f1c0fd859f182d06360fb861313de18544f885d705d2103c027860700da12044f6406d889a11a46e9847304fa378a010c0fb05d207dc27c804f00020a3c14a843f00da00840d881ad02760184757818c80430ba402782ef01f6))))) (q (q (q (ReplayFast.packedGroup 6 0xb84271826281e715642b580fd0b2a1e1c3c683810f5a113423382e305be11cc37b87830dd203cc00d438188ba0e041b087b487030b7c1fc8569070115de2bb8dd68b2f0b7417182e1185e30b436c449d85ba0b84225849c8ad715ac2ac4595827a20b4055880c8aef0ee40a7456b85be0b8c23383f30ad336a437d8e4e8ab30cbc228c4510f41148e07e815288a30cbc2284517827a2172271c097093b1f141b640f38bae03ca228c13d10a1106640e832f011e1d921fcc49d050a0fe2197c3a102822104228884d08321d5c19784e28a23192c6dc44e3873a211a251c4ff0c19127630882e305be0b8423585db0dd5125e16e82e1013a114c1b64451884a1142247c313010111460a084510742108c42044518eae0e844208077091d0cbe1d0884105ba0b8409f878d08a60274197845106d90f5616e82e107a912562e88d7e891f120c16e82df193a34fc7508d4e865f0b7416f832e88a31b54370414985ba0b840a4442d85f63bea1fdc2dd05be0c341b28c791a6e0bec07743f985c60b7c23585db0cfa1cea1f3c6af10750f5e186879a87a314ac49441498a5605221e7c2a51c1d0c5611881610a0e06d20edc0cb0275055635d80f7055e20d40ed8258812302440d881c281571aec163831501561aec07b815504860abc2ce40ab8156070a1e2c08f12810c560aa86bb04860abc41a8093014a06c20aac6bb01ee090c157862504b2000410a809102aa06c46be41c39afa054a0aac2430c4a12d400940a786ba0adc2a580ad08ba184c22383b702aa070c1dc801f0196029c515831500250ef6792835d019e3d4422383b7014e0ee40aa82f10ade28aa1d3c2430d550e0e2288e22870310bc21685db07e10dfe1518d7686f711741b04219857a08a47148ed102fe0a5c2eb880504310de62258e22801b0b0c155846100190bbe1778afe80a30474635400d801a01421b0c00d0be50c2e00685fc85e3003431842e9801a128a16ac00d09c509e600683d684d7003413541f7801a2c720e4c00d07f506c600683f8832f00341f3418d801a0f420bec00d0779055600683ce82a700341c04151801a0dea0a7c00d06f1032e00680ca828700341784139801a07da09bc00d032d03be006818c80a700340be404f801a04da026c00d01dd00c60068052803f00340274013803e0036026800d002609e40a8815302aa053c01882a71c5a144409c82d308fa06b42d1865a827300c4006801304f201fe1538544806300c40268144806300340a78153002609e415981ed1c5a01fc01881390b461a1209cc00d002609e40a78153056607b403f80311c5a307436382c702720b2c2cb85a480ff06c435a830a809b04fc006814f02a6004c13c804d056a07b42cc8360809b003400985a104f100c6006849d091e0acc0588558803302dc79f40138f82053c00681c9054e054c0f785250b2a1f540098097032204f43ba4013801a054c0a78e650391003600c800d0aee05440a982cb070500362b5800d10b6003400c82250d950036006846d003200c4009885705b2089409e859b0f4900c63aa86c10d71004e00c82cb0ad60034009846d093a123c01887c105b20b54112813d1b2615542cd852318b500c600c822304521f8443084691d55004e006846d003215ac1d382d51e91003624a80130032088c00687c0802715ac006813f0f161f8442b87551eca216a006c0190ad6125c247800d002608a4112814300fe143c1bf874b0faa1ee47b287d0803300c416a82d105b200640268d92806320ac00cc03105aa0e9c00c403180621bbc0a24019893a125c2fc8587006200642b5815102aa0b4416a851704e615a409a8700806317e400c8497091e0b1c36382e905b208bc28785c900620f12174c019058e1b1c24e84970bf20acc37885870dde15ac0a881550cc2302c62f82e9026a09c2174c2e903f61ffa378c6150592364a377c0190ad616860a0813f0f16216c2d0880a8d8f0acc6c945f9803208cc11887c085d32f2c6c940198d960ba400c823b0eaa1f843ff884f1d8e0ea44224019801a006416c82d105aa04f40a08d9301661e7c3b186c70fd90ba636585f905d21df409e87fe8d9715ac00680190eda216c3f982d905a20b5409e8d9301661eac363c09b17890ba62fc82e90eaa1ae609e874485d317e400680190d721b1c16882d5027a14446c980b30f661de45e2846905d23aac11a87a48d8f08ec3f08ec7073e21122fcc6b90d8211b42cdc00d00320494059814505a20b542cd8d930bf22f12360c75505aa166c3a746b985b216d411d4031801a004c16c8c5500fe00c45dd456b836215ac16887548d6b0b1c3a9456b8362184c2b587548d530b2c23e46839e623bc4544467f9b5e275a33dc2250e2d19d67928724876f0edc6eb465d844e36421dfc2b71c3d0dde181837706ea0efa005c00b000e042a318c3f91ea10846164821083d300040f4449188ba1242132c29104c90a263248288894300dc75b42cd854e12820cec2cd033918a615e8dde8a9711842a5433d85260cf227ac4f5133d182e29f8f768c1300045fa43c580022fda1dec2c7078904165b3810484d70ef413543e785920f9a069c4bb01a5180e15a86b486f70b241bd433d85360cf22fec4e30c8517ce15582c300a116c61da85a7884e1c7a028c64d00a2129a29dc44d089e257409e8a1a8a23) (q (ReplayFast.packedGroup 6 0x4f44e2844f1de22c5454882a507aa0b645198b4302ba090c7ef8ca304b2039c0948d83012e2e040f8835d06fa153c2dd819687ab02e42af86c90a4a28cc0ae822f0e110b7e0a48b9507aa2e441eb8ad5027a2e5423482df044a003c58a43d785763acc227813d13890f565ca8b15029204f44e2844f08d20b0415284211dde11cc54886fd04661a2416d839f00922e04038809d01b50b8e7558eeb13850b7e4e28eeb1521079639c86f88293052448f41a3855a057412181a2829305240f28141126e11a41bd893c83cb05040f2813d1165079649d8149126e11a449e8f9f1272079446f84790dc907961518149126e11a449e8f9f1272079421082df029224dc234893d12060b847bf860b1222050c2e982a7170e050c0b58fb085c318541db8f9f05d2153c17f816b0ba6133c1cd851305b217ea0f2c2a3029211a449e8f9f1272185416086430c8a13ac2bc84211206079416fc92d09563a420f2c2a706ba116c6eb83b7091a07dc2fb82970a9e0bfc36881e5087505260a4891e83c70b2c6df414982920b7a070c0e103c5052648f813d05c20f540a4864d123d052649e83d712720b844598149125a0b8c7ab88df0dee35e46a888f103760b2c7a880cf08fa247c132c0e1044a021413281e380d2042a0a4c2e10292237c24a8902829322cc14f891f05c216f445981e30df21a2c09589110292174448143d785c20f5432b891e85c30b841ea846d0cca22cc49d85bd07ae11d2170c3e7127a22cc49d83d508da0b8432f43e787aa194448f43d587ce0f5449d8419127a115622e860288330f9c1ea893b155624b420c89391eae1bdc6bc8d5111e20b3448f43d5923e0f5449e88b3054611544968eb91e7e24e222ac3e708aa08bc4644455916616f423a86f90d163ce404b837f0a4a0f9c15383d5127a02e47a084eb0c2a2a140f981bf12060d740b5845b03ed11461198fe081770a9c05d43d588da106449c83d511e205141f385bd11660a9c11287390df2078a1eac4cb1af20f5220cc91f07ce08cc48186d112210f9e46f83e7127602f448143e787ce3aac49c43e787ce3cfc49e43f3854a090c71843e79166247c170c2e107af1be4488868b1af614e434a85c502910f5622686f708e90b8e38e8f5685c3115471142df828224da0a4c0e70d5e240a079c0f3029204942b44281859217b42b54149893a1064079844f05c60b8414083f30c1e048c36c845102920f5c3b983d511060b76792839b0041052614083f3083203cc22782e305c2183c09186d908ce0b7416f814907ce125c43b84770dfa1b5c3a0839b10d1125e7cf83e7083203cc22781490c2a0a8c792887b08ee3d942b986f90fd21a2c6bd8f390a721a54311809701ce17142928e210f910f9e20c80f3089e0b8c170860f02461b640a4861508ce16843b0414981e60f547cf81490ed10f560798419089e0f52140c37b093a1144309841901e60a047928773110611dc36f8496850311440798419089e048c17182e107ae11cc36c86f90502209c345812b0ba2039c1f343f388321084228889f0c2a106407983f308ce22243b784770df21b7424b8f2510fd0fce0798419089e0b8c16f84730dee1ba42b380fd07e6222408488368acf03cc20c844f08e61be434582e305c2048c36c828102561bf436b82dd05be1dbc798874110fe21c417a810f17c91276210841888a3106423480f3089e0b8c17086110246108436c43d78832119c234888c861715e418543978d1e06c2144c56705110e567bf83b5072e3caa1c0c2ff06020ba42bb8153065f1c047bf40f3865e03cc228430f81de04ea079c42101e50a161878c7881e703cc1eb839508320e0409e828487c3117c1da83e0850b1844226849d08d20b8c17086d9050a374c2eb844d0eae11cc37e86d7076a0b7416f87410a2e210224ec8170c6a11a42cb88770d76025c24e4597889a186c16e82df0ec211cc37e86d70e8221a419782f5027a197c2cb438181e616944448419072a0f5c1c088770b92221c6ce884c8b930adc1c088770a9602b4232861308d211dc37b8d791aa20ef4401438188d20e0407b88168b4b0f5c09e885d07ae124440645998bde00c21fdc39308190e561eb80f3065e0e541fd8895113211941b088508a2f109c71a415b84c611940ad83be892303dc2488262872f0e5c20643fb81e60f5c1ca851707ae04f42cc83d70eae119430982dd05be11dc37e86d70e820fea1f0c42707c11686792875c8b3303cc1eb8395111a22242cc884c8b3719243f7459987ae138e2328360872b0e5409e884c872b0e5409e8862872b0e5420c43fb876a2104223842707f50e5609e8395059e186c197880d0e9219921cac61505be02e42718f2b08be0e522cac2cf0bda17722b9cf25102515ae32186470ae6199220cc32f083115661dd810301da3a7a1ebc0f30f360cbc3d083d7089611343cb866b0f590f5e3a3832f0f421564234861101e60b7417182df05c21b6423982850dee1bf46898dd31af21b5c2af85d70e821e441eb877f1aa20e8c3d343d78f360b7416f83d7019e2dcc2038341183d15663da85590ad30cbc0a245598e8e03cc19787a105ba0b7c23b86fd0d121b5c3a087910ab23cac05f83d701b215a41c880b88ad30b640898cde8ab303cc3cd81090f0d138e7a083fd080a353a1fccda90df611da1c0c44b05ba) (ReplayFast.packedGroup 6 0x13407245fd876a31e4206840f0bae374a2f9cae908be0ed406380cd029e013407282990716111a2a3c5470cb9170e03285c2883b3aa41df85470cc5063e697818f0839127604b903887cf053c08380ef01f6127216fc48d048a28ec00a8245059a0da416f8015091a02f41f343d5845e151216fc48d08aa00560a48245091a196400a82de83d7175c53a401582920da4122848d0c9a195c00a85f303d6113c2a48a9307aa393c23486f71af227740bf82d90bf907ae2f989c703d611a472786f71af2255c0bf82290bfb086452481350bae201410d45f39336299c2a4c44f096709b477043e787ce07ae4e389c308a625ea00ac24505b2005400782d3091a0aac0dd8ae70b6e27ec5248e7b14b50056246801502fa07aa1f3c44f07cd07ae122848d0cb20da432b864d03d62c4427d83e683d705241b48245091a196432686570966005416c82d30556184c12183cf037a33542a485d703d6006a2a4c24308b232dc692827103d706c40b48d6d0d1d0056122848d0cb207ac24a8b1106d20914246864d0cae07ac24a8015168107ae573836902921234122854905b20aac2f9856903d61ab22f9c369048a02d4169803d01e2042c0a94569803a32fc12f45498cae193432c8549162212cc27d85f505b232dc5a08abd08522d12259c6bd09f615a404e84b28a93196432b864d0bea0b6404784fb0ad21744259809d196e17fc65a44b396fe2e0c2148aca88b305746c781f10c4e3ec2229ce4f1bde132a1d5c11901b50ea616c8cbc86d304f4122c5f306d20ea42f98369091a052412286550b762d7453989a91eb21a5c3448a7d07562d521b4c453073a17ca198c4ff084618e403b8a7d06d20cc2229c45308b22da2070c0e1042d11660a485f316ba04fc4d4809d08b229cc29783a10a922d5222ccaf3091a184c6c38b2888a72da4560848d0be62d740a4824513522bcc229809d08b22db4259871888b3116432587ef0c0626a41e08a728bf300c41df45f3828a09161228af28a7b027c29781d08a5301dc64044fb889e112c4db401595522c5c00a898c896b153429e801e81db05741218215003a12d479681bd01da004a257c4fb0a521642079c4af01e50e0e37f8dad07050f8e292843a876f0bfc1f140f381e6396a1c0c6151bae0ee41db82cf070117763458c7c8b9308c451c4569938615a44e345bb8b76027c04e896a8b772a0c04d89b68ad32704214897a891b12342b48b6a8b6f185c6f045978c2e0eda079c7130b2d001607980048b4b03cc33845a181e6199a2cbc0f30db515ce0798668891b15a424640d980ee03621c9c021072515a60a081208acf32c416c8cc0891b12340908567075226a40a48b5d0dfe1a6c39b86950b8a02740c88525029a29cc5798a15055a08c47b6815d1f05159e090848d029226a45b48891073a2d722a4c07709fe1a3406d453588fe3272267c48308fe34fa246c13f02410a6e163813b099e06c4222829b1b8904860908af302421234122c0ab1651089e11381bb05660b2c7ad89c91a5604dc10e854901da3f44122844316f9133e0d88d2d093b0d946e24497812e0bb41b6448d82420512171cfd11b0e042a090c12102920b7e0478b1082430b7c09082e3027a3eac51b8149058216140678e7512b236e47a882d90436087416b86a30dce0a5c12e898d16263d944488a8285c7048416f8149091a04f4160865b05c60a9c0dd8225019e3d441328c1d05390b8e171896b1c9e1be452c848514cd123609082df027a05241cf9011091a10842808f670dfe2a0a246c9c7136e25ac21cc4690833108421842e188d23baa090c2df024204f40a48f9f05c2263458988910842393c58386f90dfa0d7422d868b1af61b5c79c8929012e14941cd838515fa0bb41ebc07709fe0cc2170cf9f05c205241eb842108ee1be43458d7b1e7214e434a8929012e039c2e285250d5e388450443d7884211dc37c868b1af63d9c29c869501ce17143578a6687670bd42158e3c85c30b044e184211c9e1be437e86fb1af619e433b804712d60b842eb83b307ae17144ab82a502ba08bc7d88b87038e3e2480e43d78c1a162c70243b38d92163c29584ff136e0e6c4d742e19e823dfc2af86c90a560b844db41c793921232090c2df0292048432d813d089a0b8c1ea81c715ae271c5c98e4f08321bdc37c8d790d1635ec79c85390d2a24a404b80e70b8a149471083d6838f11a422682e307aa0a9c20c84750df2071c2148ab713d608bc36841c793860fb45a04121827a113409089c7084211dc58b82a30df21a2c6bd8f671e72188c54980970a4a3ff451a412188d2113423a86f90d1604844c686ff073e2c1a090c44d08d211d437c8d7b0d16125c090897b0a721a5407385c50d5e2ada090c1c7089a11a423a86fb0d221be46bd868b0dee35e42c4860f057637c431d85630bae048409186ff1e7214e434a8929013203a425785b70a6a1c4433783b30871048611982a50842266c121801b0da203f402480710242039c12c815d12ad125e234849712f63bac5234497889a11a423a86f90d16125c77586ff073e2a0a24bc44d08d211d437b8d79057618ec37c8d7b12d617fc66d4419889a0f9e58b8b1308522aa2171c2e308d2271c7b28b9287af132c51a43d59526291c2148a8e86fb089400742df82920b7c7cf8b911c9e1be434584210582))) (q (q (ReplayFast.packedGroup 6 0x4c600b857900de0b0c32182d5054e062430a8b2b02d638ec0fa84c304be03e418740a58af2005c03782c30c860b5430a8189054e0a740ec81e1014a04c472a85d304bd04c603780171bf20b0c32185e30c2a093c09883890ca507660c4806f054e1854161829d002e08cc35d864304d206520c4c1d5037a0a4c14b806f054e062468e830e831307640df806f046608bc00b82a70312389c24985871d7613ac4c780170baa12a20cac5b107cd06260378017045e37e44f94173844a06ec153831282b306240424017802e01bc112800f08da056415f81bb054e40440678adb0cb6110c3098b2b0a2e005c7a8810315b601bc112800f057e06ec23681592022196c23e824f09160a9c08381e30c063a2c147815f00f618fa0acc017040201ba02dc61308ba3762020c615088d00f639483dc802f016c0b9805b007a0d341a2839b074601bc16982d9002e0a9c1ec813b007200d401b819503da00741358159055100f602d839b0746005c126842700de0b4c7a2846d061a00f418783650ae23874256403d88da00f4020835304ce196c135c3b507bd099e1698f89142d093603782d300b60b6407d842700b60e8c186801705f60d4c126850f0e5a13945b98e3481f704ec081830f06ca03ea126c4bb1415092e09e8f45140e2834507838312a1065674c86c31d6d05ce09a85b081ab28f4638895e80b701bc00b81950a9e0084236838b00b6195c1d6817308c202bc329814e80b706541c7806f002e021c236824b0cb608dc1cf846d0cb60b4c05f82a7027a04d4721903f0be6108403b80d5012e016c14b82ea849701bc01086511e4a3d520e9c8db207e390a0cac017010e005c2368195046e3d144f9419589363d5203dc15f2059005e00b807b00de0b4c117813501a6092c1d1805e81ab11dc0e980d480bf017c040815f006a07c42a18194849701bc0698017026a01ec02f822f0746072e040815f006a07c42d181ad203a0932069c017026a01bc236807b00be0b4c11782a701a6072c040824b0397057c01a81ed03e20a5c0e582710cb6061c2a6863a81a701ec037822f002e04d4069807d05a6092e0a983bb084e123a069c05f0102057c01a81f101a6092c80d824d9b6e390a125c631035a0c446cc8e4282c30c5409a819480f711b4037801700f60e8c00b813500de11b403d831505a605840cac1950bce17bc13541959c8609d4188863882c3005c037846d00f619140108135062a0b4c1178153012a3cd42d781b2812b0ed42da8e4307f60c441e5824d04d501ee03d83b5026a169c24d407b876a04d42d3813505a608bc153802100f605840ca824b0129065601085ed0a16196a0b0c135027a0b4c11782a70c7e06cc0af8161030e386431d85b703e6099c25a8095872a196a03dc6171c863cd40d984e50839005e0378195012a145403d807d0446005c2dc45158936025219dc3b51e0e0cea04acf4500de17040378195012a1454213822f00c237fc72f815f0b5207c228ac3a305a608bc28a833b8676020228ac3b502be00d40f885a30ab102560ca806f08da025219dc06100ca31e204ac095084e0eb204ac3b5012a00d42478061010238d41868e1d0ae241041a285151df502567aa833b00fa02520cac2dd1e8a0652285c45d0bce17bc25a841d0c66099c0df8030832b01bc117846d0c8e109c32a850b032919561178427076a065471a85050a120d0c70e857106c639b416a80310cb5191e03782d3045e0f9c32285af0b3e06cc6db839906ca0c3a322c22f000e057c31f8e07035518ee14b81bf04ea179c00f456982ba15a230bcdb70c2d092e13b827509d237a414b824b096a07ba31cc24b04d50256169822f054e16e40de80951b1e11145958e5c89ef058427b463182be06b46e681f08c2f107427381b2883b06cc20e81aa8c1706cc0d584c11d150c4e268831303dd180e56d867a851f3d44081828f075906b60af81ac8bff1a5430e89bf0a562742028cb6f023e01420cac1b3061a0ed463c81951c6917ce4a98a1f14520e0c51345c9852e06f466a45c185a604ea2dcc2d3061d0cfe19f81f08b6b04d471b45ad816a397a2acc13b020e15640d981ad02be02022acc1951a0e101a2a7c2d900dd110e22185c10539123e38f848f0811141e28385c889e726b45bc8de51e7108c6156815d04623ff47a684f28a7f14ac45b44f7837e007a279c2ad1edd13be2da84f6883b1304286440f83761aa2189c03f1c310a5617d835281a332740688cbc851f053c111406f80de2dea111c2230152004a13dc61503760a3a037c06f0c2a0ed422f844706ca2ba4167838b061d008e011824304f50a462a7853f003d088e14a801281cb06ec11181ec80df03947b5806e850b13bc23b42518002094202dc05b0b5207ca0edc2bb156503ee08380ef01f60252037c46d01ca1564159845f15d202ac7de86bb014a03bc00981db050a109c0e1814f06260a44721840f00de3564043440f9a4a13cc0ae85b904c10a161da828513c503960728afa881b16b41d643e788da0eb20edc2cb03b50ae623b81d301b5039616e80e4852b03ec74740e581ca11342258b0d15d2117c1da846d0c26111c1b2836301de1074018831118f2103420785d7071611a409d82b90b9a18ea072cae901ca040c1f340e595d2117c1da85f302760a4414a82b9088e0d942fe83130026) (ReplayFast.packedGroup 6 0x1ec007805b11a6292c52688910a56258472786f91af6381451f85c5076a117c07b83e10c3d0106024813d0092016c03d804100ce05b400784890012108404f8ec7089611dc38186f90dfa02fc34586791dc2274c4e782c31e563d14069852f1f1a07ec65540678082003c0338a9b1c9e108437e86890dae19e41988a7f027a00244b8809d01ae036c05f8071084e0ea48114067827a108423b86f90dfa1a2c6bd86790dfe25bc29585910c0e3812020c16d001e019c0208189128a0f0409e88b8831311e46ed4041801e112c47288e311ce393c37c86dd1af60f4445288d5076a117c35d849d008105b6007844b08d210a423a86f91af605b40c482679d8e3bac09e89ce83132a6c1c1813d12dd05b64a28ddb11c501ee0c4800f00b6012403d8f9f084212ac0b6407b8842016c00781890c6a01ec234804904ce3bac218813d1301099e09e826392c20e0c526407b80f623da100c4770df21a2c100425f91ae10c448b4189884201247cf805b027a11dc37c868b001e112c0c4825f17323b8476389d284bf11dc37e86890df21a2c2258d150bae097c1278ee11d8e268212fc1091e8a006c05f8f7904ab297c129c68b0dfe258a127c965070629b20c4c4770df21a2c007844b04a211a468a85d70312042400d88d504033d6421888b88313235c48b814d115505b65708ddb149d03162e980f902d9016e2108049027a0124129865703120804155846d001e002422e8db300b602842068cb880b7012412986570556117431785c71b66150429b801f06be016c0078613089634542eb83111c860b0408181091bb2093c1b280c480b7016c097c13d0091016e23b86f90dba012412986570556112c007812f08ba016c25c8db284a706241f3424b93463d645374189801e012421383b51c6a16c422e82ab0c260b04081810900b606241b281c501de0a7417d824b0b7e094c1ee42519176239c126c4210a0504be097809d013e2582097cf17114d028609788bb0142239a125c45d085908061bd804881db0acc07640fb81f619b20fac25504a1055614b815483cf0af41e741e1856a151a0e9c00f05bd072e19a8ea08393113c225897882c3003c0b0891c82b72dd40698a78816f2cbc6ed8a6280f7234c477843911f101260ad875900922afc563800f11da290c03d806f8832376c2998435068d017e03b82848093056c3ac846d001e01240e481091e8a051402f82bb076a17f422f85b10725017e02f89268093003c0ad846d0502012403780b91e7e247449288d90abe02dc491415b88da07240848f45028a031c06684650c260ed4026818907f616640ad41c980de24320d6c0a111b105d623b86f90d1605d459341958cc602f20bacc93132d0586492841911b104ee15885cf0c59034e297858c816f0a84385406f801e012405b806e8177112c34386890dba1bf473c40b7817a2b8a04ac931126a1584477407b9486027c55f406f94c62cbc5938ec71565017e5bc8ac914f63b1c5b240438392098a01fc175008600fc1314049809211b457180b70cbe12440a2404988da19940a2801789222b8a007c06f002e089415382bf001e0b6a018c9170e7222aa007c00f2022005a016c1090bda0e52007c06f002e0894007806f002e11b41da82bf044a06ec1538603027a033c7d58f5103c6160c2be865b00b600c422e83650c6612c4187854d084e057c03d850d0369005e03780d3002e02ea00ecd7b0401005e00b806f01a608cc02483a30582021c0ae801d0386041c040401780de034c11982c1027a00b402f8f450212005c328890b0b7a10840e982770bae3454474405f821216c47a2810900be0582016c02d002e2302016c421002e01bc0698651027a242c0ca85bd1a26374c2eb83b50a2e157c03780d3046602546db8e43026a041c1cc83650b5216e4322815f0059025601082330582141c09d8135019a031c0e580950c8a004a09dc13b0b5e06b46ff81b2831f139c20340398072007601b801d1965034e0c781e71556034c00b806f06f607d20c7c01701a6233445f853b084207840c788d083c318540f0420199ba17720f3c46d01a6005c0f3865b0c263c940fac8cd117e231c468844b0851079e03786150c9a07867928017119a233c46384210a5611dc37c8d7b1252381445188c10b8a2b4c07b83e10de9076646688bf085223420cac2bb11d5063e2b0849e81a701bc153822f01a615120c4c61912f904c615383d4805b397c0f8401780de00b400b82cc805b0b74016403d92be28f401e8f38805b01bc00b82a705820b6c016813500de08cc0ca403d940e02744a8402d80de00b4119822f08da15c4220843d0262144c186834b068600f42034131826201bc119802d08da15c421e8441045e021c1868345069a10242508efa826301bc119802d08da15c41b28445087a0b0409d830f08020eb409883fd052904c6220813080ff130c130402d872200b400b807f00dd04c6213840681f70b0c18540b5857a16da052c02115a500b6037822f002e0a9c052802d03ce263c125402d80de0b440378233014a124c0c482a7005a00047a2813b01f60a740818169049d00b60378233014a124c0c482a703ea00b400b8f45027611f408180bd049d0296037822f002e0b0c6fc8643031e0294098806f045e02d4730801702760ff42028421193a343c6a780771be9)) (q (ReplayFast.packedGroup 6 0x5ce06b818502e506966bd84690896188c13e863d033b157c0f14185844a0a9c23686ce8273089409c417382ea035c0b98469082a112c23786f71af211b432d824f207a0a9c1ea894c82e711a420a844b08de1be41538173044a0df411f88a882e711a420a844b08de1bdc6bc86f9026e06741f68184826f22dc21488a681af28ec0ba8017026e404406b413983761cec327827d0abe0b9c10e852502e5035e2348415089611bc37b8d7902721bdc6bc824f01ad04e681e88ea826f0a9c0d281bb016a09d42a18139026e062c1b5427584660a9c0b983730b3e1512128c469082a112c237824f8df21a2c37b8d79036908fe39c8908834b05d422581a508d2105423786f71af2176c81e8975130207ee121806d0b8a328c4a6415f83e607c414b81bd02be06c413a41a5846611a420a844b08de1be437b8d79034a1a2c0dac1671e6106961538185033a007481e88a6833b40f447b4185a07a23a20bac4690896005c2368149002a0de40e986f9001216ec345819d075a069421481b5019e05d41a684dc82eb06141148174836b291c7ac897a834b270c7758a8e833b05241bc86f90d16074c0ce846913363bac533419d802a074c24682ab061205d64ee8f5912ad059e13e873a825f292c6ed8ade820f268420c896481af25dc81e899a80f3106c016c5db1a29005e01a8017005a2b6c593406781562bc202dcd7b008d00d609e802d006a019c007846d00f2016a033c02d002e019c09e8469001e2b6c06b4067827a005c01686350b7a019c48789331202184c0ba410392623b8454340fb937624c47758a8681df36ac02340bb81ce17443574035805a28dc09e803500b7003c00b8a8b126a108407d8189137d00d6016805b006a0aac315403588d200b4116805b027a003c51b8017195e00d405d86d101ad02ee52b8eeb1315016e007802d146e005c05d8a8b126a016c210844d08ee1be43458ee1025d02ee09e8657195e11a4007802d146e005c01a80bb01af29947758998817711a465784750dee35e437c810905ae086403e8eeb12a901f6544896907da295a01ac06703f5005e016846d002e003c03c8035005901e67a882f71cea36e42c280cf0ae2040c083840507fa100c1d6836306ca004c16a80790cfe08fc10f407985fa01f4284835280df0f4437f88e2809329b4535889112c900d60ce85e90bc615d47658a3708da3d440678145080a0e6482085af09de0d8c1b28dc1094a007c077828d1b96059c0da803500f1005e0378049002e119409e8613001e11b43318ea91c16130c2ab851b1bb1012600b846d034a093c0a2802d013e003c128824d009210842978e4f0176035c37c80bf0d163d141254251813e112c236846906f23bac37b86f90dfa35e436e86890cf20a14234895b04a213d2127c1a500de11b40a28613001e00b41278a6102ea29ba127c00f005a0de437b8d79049e11a44b2894b04a3042410c424f86f21bf434486f90d16083e04e83ab1b050696037802d08da06940a2802d001e112c128846908ea1bdc37c8d790d163d6445581090432228a0d2c613001e236446a88d702eb3d1408481e7041e15920b0c09f034a159a037c017005a05d409e824f02c2027c0378adb165d0586493846902c1093e0078adb14c505d6236865b001e1224016800902ea093c04f806f198214bc56d8b4c849f09442348421040105d6007802d15b609b41274017850e05d4147813d002d0a3e0078293051e04f45bc8927013e01ba147c00f051d0a4e147813d14f50a3e225846908ea1be46bd813d016d05d6147800f050e00b40ba822d0556195c2a2428f850e003c14784690142393c37c868b1af6093c0698ddb13a50a3e22584750df21a2c12784191eb22682127c24f17320942127c24f11ad0a1e56d802c84ab095446a4175884205d2142c52f06e2035c2c68355017e157c2b842818abe082a13bc2c51c1d09c6455809f12c909ae7ac8a5e84d33d6453041c988d213b431b41a58a5e1bb2097c13d137d034e79c8f59153d012609e89d08083107c0d28a7c805b01240168041027a0722020c041001e00b452288ef009204bc56680d315a2393c37c868b1af63b84023897909c62b3a097c041005a01240698f9f15a1034e2348041001e00b452288ef00921084777813d12f100b601680410092034c097813d02db113c22989ba825f04f407dc44f089232bc1b089be81a70124020802d027a113c657809586be262a03dc4ab008d00b609784210082003c03d80950092034c01680fb08ee1be43458ee1137e0dec4de40fb950e2a2454584a70c9a157c07d8a570d92149409d402d801e025401682870d1635ec7708047137500b6545802d14c9034e49a802d121d025621082bb08d218d42398d130df202542b0868b150e3b844dd407b809204f40248041001e00247cf816d03f601ec54589bf00b6026c65c8235145d01ee0b681fb01a6003c03d41fb92660d7c480416d801e3e7c033816d151612cc4df41898a023b820b6c07b01a70b842108d151332175c084801b131501ee2108d1514ca295c2eb81090035019e2108935116211a4487847307e6240202dc6570ca22e32020c05b00f6010403380d3013e01bc56f852f15be112c23684211c9e1c0c37c86c9017e1b742af837106aa15c2037c44b00dd034e033804100b6062447b40678082) (ReplayFast.packedGroup 6 0x6c47bf80231e55036e651804f0bd6061c6ef401d827a00c406b803f003a19347618150803b00c415684510896105423384730df235ec1218615042a007411781d504b617144678c710a7e187200ec2ad00621854121844b082a119c23986f908a208542e48d7b003a22e445b852b0c3a3f5c451401d8896105423384730df20ab400e88cf02ba328c2e9833e81a700c400b80d30291035e02680d58062005c0a488fd01a70dec2258467082a11cc37c8d7b115224241e88f9f120d02de0e082768143117c099849707c9010e16580cf01a63d4201fc017029100f60ae80e48063112c00b8031048a3bcc20a803f124e11c437c86b10dba02845bb804301aa00f405b8a7b013e14bc1b781cf008205ea05bc613143a03b459840438896105402140a1806200fc493844b002e091420a8ef308e202dc05080d514f6027c37e868908da036c038823701790356018803f15f502de0508031007e395c57d40a18896005c0188245082a3bcc01f804388e21be434584f315f602ac598403f806211b4021803f032a02dc01fc0430142005c0188245082a3bcc225846d0cc6035447e83790dee1be437d86e90dba19dc529809f16f63aa470585c50a4a01ac261836f06e2171c01f84370be2176c30683f11a0a0c740bd40d5882a041a021c0a1002e00c47798245007a0de437b8d7901aa04dc06b82cb0156176c31b855f140608ac0c080cf1ea23be40828042828f090c31281b11c51035e018803d01aa005c12284150896035a09bc0d5016f00f401880a106f21be46bd80ab016d035600b8031048a03545718ab913e9041e529843115f103fe46c8f591159034e0dd82211b8e0814034844505c50136574845f0099028601e8017006211b41bc86f91af6034c33180a1017a0914225841501562cb42ed8b2f09fa374a050c031002e09141bc86f71af200f407f80a115c606ec23282c708fa092457480cb053503fe0698017006209141bc86f71af23bcc050864f0e76157c13e80ff165a3ae459740ff8062005c7798a5b14323ae450d40d3807a005c0188245082a112c069822701af02ac2ed81db1ba503561bc86f71af20282026c29b026a0334063814f009a340a069c03106f21bdc6bc9011002e0914050d03d154500f65bd8031806204f400b80d7007a028422580d301aa041c4e889c70f6225cc23384151b2a14bc15c86c90dee1be437e807500e61ba435886dd0cf2073c1b8836f095e16440a3835706b2134c34e8e030ae6168418385d901fe0fda083c24d15262a7426b88910df22a7c34585d11b06039c357824a81a7028406a82a501a6271c4b984670832274c4af8657046a1512069c26d06be034a06ac99504da09a201ec44b01ae074c20a846708e21be4345803d01aa2bb44d182a71b06039c507822f0ad20f5206ac03d0896035c0e9841508ce11c437c868b054e03541218107045e0f540ce85c919a1041e4af80bb1b05035622581d3082a119c23886fd0d121be4345820f132900f609b844b01ae074c20a846708e21be434582a708da196c0838131007a090c06a41379476112c06b81d3082a119c23886f90d1604dc4d186ff16a104de06b81d30896105423384710df21a2c0838d7b054e090c06a823102ba328c29282590b8a039c30e8d8313a5041e4ca86ff1645035e22580171176052426b86f90d1635ec7ac88e701ae251c1e889491232005c0a4890b0c26035c153821506fa17240ce81d881af22ec26b86f9121608cc51d82a7117600744a44031827a035c0ba844b0062002400b810704a204dc138895102ce078c11485f50bb632da0b3c6570bea146209bc107089611a420a8473001204dc0b386f90d621bdc6bc864f207a1cec2af828304fa14f44ad897f045208640bf87ce82cf112c234841508e61bdc6bc896f0852258406789610c9e0a044a54137882a0aac32b8309026e027c65e8ed318ce01dc1d18952826f0aac32b83091295041e2258469082a11cc37c810702ce04dc06786f71af222ac327855f0416228a0b3c8ab0556195c18488a2820f1a2c15586131eb2235446b8243042a0d7c2e886ad04b614746e840d782ea112c234841508e61bdc6bc86f91af600c400480d704a2041c0c2848902ce06d60b0897082cf11a420c896f02ce3a420c2c175006206141168469082a112c23986f71af20b040da82a5047e193c4ae855f139a086211fc24310a6112c23484730dee35e42ed864f00da157c2e28d430d1e03c40658ef9002506d62348415089611cc37c82550862264a0c2c469082a112c23986f71af2035c81e846904c610c44c040d7889611cc37c825f04022354452848511c900c601882c1002e035c0dd847d02e7033c1328f5081af05d406b803102e611a420a844b08de1bdc6bc86f90d1606140da81e2830b05d406b803102e6112c30982a704a206142148975042a17244a6819d845e1164098418588d2105423786f71af240f44bf4173889605cc1128469082a112c23786f71af20674327417388d2105423786f71af21be43458185026e05cc21488e902ce069609580e70ba20e9a0b9d03d11e900c60ba8469082a112c23786f901ae0a9c0b9823f044a00c40d2824f134106961128469089611bc37b8d790df20e0c27a852b034908fe225818503c60e0c5a684291575078e27a842912ed061648a842911d5)))) (q (q (q (ReplayFast.packedGroup 6 0x4b4021807080eb01d40398067027a002420a846900fa10bc227816d12f2176c23b86f70dd231b41fa407d801201f416082ab0c26028405fc243042a1ab42e8851d04b607a46e840a19b2a1bdc6bc84cb082a11a455389010c9e157c067837314ae3bbc1058954812b11742e8812680fb2c2c4dd84d70dee35e423480fb06fa40f45664075802e019c0048b7f027a26dc27d8469084211cc58386f71af2132c565837d02923bbc541407380e61d64039813d195d01ce0048067002e12340398075164e00245b180091b2a1be46bd8b61008e01345384075827a01ce00b800900ce12346ca86f71af21be40398b63164e35ec5b084cb008e269c5788abf14e2090c6c382ad00020392039c0170012019c2468d950dee35e437c8d7b0d1601cc4cc8b3d16763ce437289290996025c532852509a22ad2039c00900ce005c2468d950df21a2c37b8d7900e626f45c5806d09962c341be8ace80e70b040048d950df235ec37b8d7900e6132c0238d950df201d4152824300fa0df4638897880eb365437b8d79082a295c09c8aa680e71a2c4dd8103054e0fb4585406b8156002409e8af080cf01ac004813d00ce2c9a035c00900d6113c6578095134d01c6487809b14c901b65448ee1126501ae004806b00e201b43098d950dee1be46bc868b06be2d944d38b27207a090c55f901314e23b8448e406d80e2365437b86f91af21a2c6bd806d16ca269c5b1903d1e7224a455f80970a4a066c5388f67123901b66ca86f71af2105416082a500e626fc4de85db207a01b44cc89790b8a090c357825b10a61a3c07881f50382004a039cd950df235ec34586f71af210540398b8d0a721a5407385c50d5e2cfa039cd7b0d161cec81e827d025604b4073809700e62b3c1be8683126501ce17386950a4a17143578ab5033629947b3890e80e301c45878d950dee35e439d827d207a1be4345841508ce24044c5812d1dde2a9c04b81e114ad01c66ca86f70df235e43458d7b13162c3c586903d05462bc40968b0d154e025c494852509a201be52b8f67120101ae004801717062d7400b8009136e11a42108473166e2c1c37c8243054a31c41af8b80809308bc7604041854e114200ec2b5003900c616780e11e5500761218fdf01b5002609b8031003a112c00b8009048a108423384770dee1be437486dd16f601242cd87ef0082033c2c28f511cea03f42eb83f707ea0c1421b83af07320d941b1806b013e0dc4292852f077e174457b406b856e01ac313855701423e3c07a82f080d71ab45294041802e00c400e813700122dec12284210092166c23b86f90d621bdc35b823b0082157c2bf85790bf214942c985570d92131c53b8ac5013e06e415c8a1903a201c413e8a69035d010600b8031003a04dc0048b7b048a1084024859b08ee1be436e86f70dd2119c2258f7f0bae01ac04f80410e060ae405f807500e63cac07e83f5086e0ec41b8836d0a5e14c472c8855158a1b1406085a080d700c47bf8017026e00245bd8245084201242cd82cf056e294c35d86ad0156077c03589c90bed012623b86fd0cf2119c23680490912199405c8db90abe08ec0ad8d31083201ba024c4670032041a004c13d00620dec2258031003a04dc0b4841508ce11c437c8f9f002e034c1528009019e36e47a88e7505b2082410f82970d463eb2004c01d00623e7c09b816908ce112c20a84710df235ec004848902321bf433c868b0dee1ba4167846d025e01242af81751e6209fc0b0858f04820eb407e83191bea18041fb4175841a06d20b0c6f90d161bdc35b8f310dfe09f40ff8a4c82333bac0b04049803a00c409b8f9f02d2119c225841508e21be40698489001211b40248319075901267cf80491f3e119c225841508e21be43458d7b025e1bdc37481750a5604640da41758c2a0a9410a80b91efe3e7c16781750b8a174c30e8143036a148404e86cd197505d612185d7054a1a3c0e180fd04de0b641fb8df51a1104be097826712de1bfc54d416b838e084c0e28b671e55034e24480091af61a2c06981b50832094a0b4c01706f6123209bc169026e05ac0ba84f115c505d62368137028905ae09b804d16f505a609b81d3006211b40b486650172157c0a2804d165e112c20a846708e21bf433c820d165905a65bd8019009a2b8a09bc03106f604f40188f9f002e04dc0b4816b09ea268422581d3082a119c23886fd0cf21be46bd852b0c3a16342e2855f1efe12647c7855312a208bc2fd416b854e185410a803f037e174c2e5819682d33e7c4c8844b03a6105423384710dfa19e437c8d7b132614ac0b3c61d0c0e164209bc1370039035615380d4826f112c0e9841508ce11c437c868b0233360c04e8119057103560118ebe807f0a9c0118ea4803b007400b80d5007e052409b80ab121904de2258467082a11cc37c868b01fd01be2958a76807f035400e8031190a04f4018803f082a119c7cf844b08e61be46bd868b0402229403788e481db084c07640d581aa035e09e88fc81a709ac1728928803b007406980d7121904ce80281aa81af04f40188c85002e00c47cf844b0292105423384730df235ec06b40ed89323dfa06bc8ab122e0f4448a40d3803a243409e80d2803b035c055801d16f5036e12182c901b503966bd868b0405008e0ae8615055a08540de82c904863f7c0b581690286) (ReplayFast.packedGroup 6 0x1a241b38dd7075e015c53e80eb01d2026406180050db1012e590899100962c7a02bc41f08ee1bdc6bc805f009d014666d869512c500e63988038809f242c265890680732c142148b00806b110403e4029809e00d4014861500360144038801b001e015c00682a5059e28340ae822f007101462268029006a006c0e9841508ce11cc37c868b1af6028c01a8029009e006c30a805100e3035401f83c91bad014609e801b001e0a94167805700a20b644a8815d007306ac09980390385014605c8f410afe032201ac029009e00d4038813d0b7a0b6432682a50c2a11b400d835d00fe239445c829f02de04846ca86f90d1604ac48b80e700ea02441cd805080ff16f400c846d02de04846ca86f90d1635ec03f80a39e7214e434a89290127025c07385c50107149405f407f914a011c45b4071809e00d416c80290c9a006409e82a50c2a11b400d836706ba01c4121859503ce0484233841500ea01fc1c0809101063bbc68b89e107360bcc0c3808d0cea29fc67a850d0332230a048c6cd07861aba041c9cf12ba0e6c4d9807709fe32040d08d2080ff090c1678615089a365437c8d7b18e2375c2cb838100fe252c046818d028609bc28e81c3012610ea03fc2430542336c31185c50a4a1a3c048843a80a33afc041805080eb159431481350c821c02038c13d0c9a11b4038812108ce105403a89a11dde29b203ac415027a006c00c8615089a365437c868b1af6375c1c0807f1e7224a404b83e2806b00a405c85791e82013c00c82a5059e185416d8239014601d4792803481470a941218151011b0594664407f92ca01ec27a407d88b60ecc1f2407589d60b3c0b5404f8052013c236807d0289013e00d846d028a01c4055835d0c2a118c223872b055e0b3c03a80c7019a013a03ac2cf1e562d9c071856f145615e42bf81c5038e27242b5854b05d101c630a807080b7104c03f404b8576113c6e98d130bbe17842b1804a805300a403a805b00363674046813d13a2393c37e86790d5a14942c884ff073626d2046c05b00ea006c2108d9d08c20b7423482c10562184c1ae8447075e174435680bd0772149400a84f9207a1cfc27a85db1b52090c1fa868f0a4501d602d846d015a006a02dc05b011a2dec03a848d084200b422680ab165d023602d89ad003610845bc808d073e2dda046c07b1ed629ea02dc05b00f3006c2368079082a173481e407985ba048202dc05b073e006a02dc13d13a2274c03c84671c9e074c37c805b12e501e6236865b13a2274c75589730262257a014c0290085012e234844f08e61be43458eef0dfe11a422784730df235ec689861102460a8c1738621029603ca014c39f05ba01e416e80e5089e00a42e886ad017a149400a8f470df21bf434586b10cf2012c14f81b90256039c7f281cc80971ab429285d11afe2a742c884ff07362a02014c44f05ba03942468f470df21a2c6bd80ed01ea1bf4344846706ce048c07d860f05463ce429c86210c46025c01480e701d2171429285270736081c010830105fe0ddc6eb857701a60ebc36c808d0cde0d6c34080a301b23884111804b0fb2169206cc7f71502169406180d881f73d1c37c868b1af603b42368a9f16f2196c0988a3c81eb2ddc5ce82a30a72188407385c50d5e2d3a076c0ed1de2011c4a340e581ea02f420a801480f3113c07280bd00f2005207ac415091903b6233855b129103962468415089e00b206dc009161902b615880ac81a735f407880e31ce103262cb85f6818304046be40bf8702081a056c5d1017a10cc33140a585f214a2050c61308ca0d7422382b7015a152c2cb83b902a6053c174832e80ff176c6e9407d9ed6006a03ac01706ba0e6c05240739b2a0482038cf25003501be0228302800b1afc002406d85623fba035c297048e0322033c38707fd014e19f829700fd00f6156803c8037010400d80708083010400d8009164e04f423680170242007400d8009195e365437c8d7b0d1610542338b3d1332243c7778f390a7224a434a8a65012e039c29285c51c42281a027c43f01da071200ec00915ca006e03580430012005c00d8067009e269c03684d70df21a2c2278053009e1854158821504860074538829f0256039c35685d10a3a3fec2ab401d809e0b2400e8a1280a7192414480b91e8215b42f2814300a604ea036cb5d009f185415882150c9a129c7a0851f0bd6050c027813b098e3ec2033c01b00122bc4020c37b0085006e5bd8caf00860b2430a8009002e12346ca86f91af6019c1528243042a010403689bd008e25a401f80d51fbe06f407c85d30362050c00d406d8b120a94121868b18e201b415282430592008c01f80d51fbe039c09480970ba60cfc0a182d91e8101061218caf00823e7c4dd4041854a1a2c6388b8b008201b2033c043195e005c004848d1b2a1be46bd868b0592262c5868f391252025c292806705ca0a9c4fc822f02be07cc54285e50bd613da033c68b008201ba021c00900862d940048043167e010c004806700e60aac30982bd017e2c3a039c0170012010c5c18067171a11346ca86f90d1635ec09e89bf0bfe14e42e280e70d5e2c3a038c009164d010e021807300ce00242368663017a2bc2021c13d002e00240338075166e2cec021844f1331010e00480171b2a1bdc37c8d790d16132c4cc8ab50e76193c572827d0abe)) (q (ReplayFast.packedGroup 6 0x6ec15380b503160a443ef804c802f11a40028adb0072001400a85b3002d016623480198bb6184c0028f5101fa375c1d7801880a3001400d804f8c261544026c2c503760a9c268829d015e02a412480cb02b2004a023cb7b007300d4021839f027a00e4234800b006a010c0028af715c601345298eab014e2be201cc00b00710106528821913a900e602f8035800a256400d403196e229c2014c9091d56241a00ec98911fe3bc452a401987f20fd200bc14913ba3bbc4ab400d81fe2472005c01b073e0014067801b008200146dc8005002e002c1f4846d01ee1cac231839b0856016a005c041000a11b400e80051ea2002c12180410052005c00282cb08da05141528225082a00342ce81d703ea079c12d83d31895003616582430f4602f400681b101f20c040628ebf0aaa000421d8dd68017005c1f48e8916ce002c2fa8041005200140fc846d028a0a9411280b302e2042c034841500a233340688018805300140678005008200a400b83e908da013c157803908be1aec07b80470c2a02e47a08f2b006209ec2bd85811f1e04142fb81f70b9600d2023c0051ea2005c1f480050052013c01c85f5173603dc35d82af0596011c02c81050376371c0ae821703de095c1304059800a013c00b83e9005200e400580f708be01641cd805b80420ef42e983b680b3005c1f4846d00a30e6c21540399ed2051a00ec01d028900a601480051ea2005c1f4846d000a013c09e82af05963ef4055804702aa1c6c3d1821700720872027cb7b000a0b2c02082a505b50106020801a80630a5c121803080830014236804112b2198a020c0051ea204d402040498c2a184c32d4041800a3d44020800504520a9400b83e9059611b4027804712b20234165865b0bea184c2e8829d04ba37b40788ddd067a042c02481830c160602027c229054a090c53a817f00b2086c0e08ead072d01260c18505036501061528005059611b41be80411e56196c16c80950d5a152c0354041800a0df4152846d0082090c04a865b170e084416c8d671efd010600b83e9000a0df41528171021601a416c837d059611b410b8297012a0102023c29701c1005e0248017008d012616e8047891a005405e404192b2196a01cc9c9011100a60678004803b0a9406e4019999a32f46b08d0f0116015426f8726801b07047474009854a08d47f04005800a00a40068009154d003600c800500522ab40068ab108d200742368aa113ca00e4557865b1d5628fc15380488073001401488e900322ab472786fb0cee10840068ab108d200e44ba8eef147e074c6bf85db0b8a128c1cd8aa4807304f400e400d800a00a400e800d155e113472786f90d1635ec09e897512521a54151812b01263ce2014c0050032007401c804300721084020813d084211dc37c82a508da125432d81310052279c1218c7113dd00a60e980291301010602082dd054a234c0a4813d114e16f426b829f11d61be4121868b18e204ac05d88f680830b74152813d08ee1bdc37c8d790d161ac4020844f1de2293c5208a4704861cec638827d034a2932020c98312c2011c4bd89810e7625dc05e86ad050609f4121806c80730104236800d05ba048409e8039009e11346ca86f90d1635ec051861500e225da027c00d0c2a01c455d403988da048401c88f511ee234c2de80ef1b2900e62368121082a00e4226804f008f25fc03d8960807329342a48980803b0014551846d003a051200cc04b1f3e012c0028019154500a620a89830bb607ec4bb401d81562aca002c029000a00e400e80470b7a23f4454801b0ee224240e9804f9b2a1be43458d7b0145011e01c8029000a00740e9800f08da006c20a80470ee2013c37e867900a2016c58f89ff045e01cc292859109fe0e6c58140738e860e6c21582f90a522c0a02dc1d300361dc402786f91af61a2c051844d03a6006c3b8804f0dfa19e437c8d7b082a003c2368991129e08bc02d852502cd016e3a1839b085602944c44051800a3e7c023404f9b2a135c2268992808f00e4014800516f6007606b801d08c602c4584800f06d2105415982cf0c2a0d742238ae9009a0e6c1e183c70aee0be454a83851bfa408a01cc005005211b4028803911aa16f447e801b001a24247cf8907008e1cd437182dd00e500e6028801b005200142368b7b001a016c16e812108ce1054027803880b700140288f9f16f5014609e8029000a014400e82cf14a62bdc210807b01422be2028c39f003900b60168992809f119c2268d950df21a2c6bd80510b8a00b429c8f391252039c04b8082805b258c7558990800b00a4027802d03a6012c02d8043000a05f4576400580860e6c002405b8576114c4c8844f00b500b6007836900be012c2368043082a04f40168663089a2aac57c404f8052012c0278075121629842a4899480eb0aec03a85bd1d66241a03ac46908a62974775899080bf04f457d404f827a010c025804f0c2611b411d8663084234a4754835d0d99013e0258029009e017c48585bd0852241a02fc079164229845918f651329015e7758a5c809f012c014804f1642298426c8b22809f00a409e8a530aba2be457b84210a5a0b9a025c39f008500e64c98eef14bd00160218467004200e420884770dee1be46bc868b009e012c265882516462654307844d0a720dfc293812308ee1bdc6bc804f0dfa) (ReplayFast.packedGroup 6 0xdd41e3401380ee130425f84bd0a12121c01280270066004c68f80650d3a06843528e491a1500ce03b84bf004a346a013c38f071a009c0d08d1b190e001469486730226338a013c3cd1a36342c0138d3309b605e2013c6a70d3e004e0098e951a69009603b84c1097e12f428481a9033e009c6488d491a1a33f401284b70d3a1a947258d4b1c9234ec1c7838d1ce601e46a34027805a12fc037802d097a130425f838f071a00cc013800500e611fc6ae4073871e12f401684c1097e01f403d807280fb11fc666407b806201ec23f8cfe80f71a9c34f84b708fe357a019cc69006631ea03cc4db00623ac46624077890600b203acd1b1a3e0104694406f80e201ba039cc7b1a1a001423f8d0e80df11fc0374033994e32a46488c77006200cc205407180e201340028d3a80e3325c0208c9080df14d426780498092353a036c38d1ab9019668d8d1f0092321a02fcc9f00b2324202ecc9d193e012c64b4013802631d402f811f19e9002609f80088027017c67a8013069e1b4a009c05f19ea0174679804b19ee01046788349073e017c67a805d19e6012c67b804119e200ec74d8cef1c92017c67a805d19e6012c67b804119e212fc6cc8cf907d600ec74d8cef09c2004a02ec38700ba182402f8cf5073a003c678805919ee010c06f400f8076003a02ec0650c1201bc18b8f2500da33dc02e83ac80db019402f806d19e901be032805f19ea139c67b806d80b2399c678400f8606121c007405f80da0d3463a833719e60d04678805f19ee01bc036834d18ea017c67b8341163633c2037c4d513b501b6764800b884a002a02fc47f00be31d41a8800b0855017e1a5847f003a000202ec5af19f5006600c8141000100660a08018800b0ca4002405b8656001202cc32700090156211800480a3105c002404f864a0012026c3230009012e190800480930c7c0024047863a0012020c31b000900fe1968004807313fc002403180aa00c201ac4bf00dd005600a82451d8a1232016c0190001007603b800480270174350400f80ca0e1c02183168013003c000c051027a0002002c0050026001400e8b5915de013405e8008803b00141d2804c80132d6c1ce80088027120c02640098026001448d8b5311220022002c1410009004e09f813d009900264d28141008100060a2804b007e002402382a5003a016c1218ebf10a6000405b80c10026058c01a401d80b20074024873d054a00e40168c710486016a016c02d007d011e152803f0072039c023801d009e18ac02c80490e7a1a2c29c802d86be00b2027c047003a039c152803f058200e432b802d0a721bcc07c80f10d2617146bc805b0486096c0fa804900b207044298012809340f403c4047807e00260048034807f01241bd80390092012c016803f01ce017c1be8047029a2564027405f80ea017c06a805a80bf0164151804703721b9429687330d6607340ab805b054a3afa01fc02d009600e4024807500e21bcc29685c5008e00fc02d40498072016c025801d00f601d412182a50092354439e86b100be31c4016405f854a090c30986ad017a17440f3825b036e0774023829f00d9012606082a50486016403988530da2012432d80b700be004a03dc46b00f3002c0a440758032015a018c4db1d05005e00b80310136269a021c4571bb1007e674810f19ad005e04e809f0085002e00c804b001e0b74005801700b60a94160837d1e8a04241218ee70b5603347ef85e70bde3af4046801e802f013c005813d00720a9416080471eb21a6c39b805b15b63d140848ee70b5601640668ebd0782015c18486571bb6005a029c2ad03e2014c0f6402996c2050401440579246050402b404392ce05040214073803200d4114814100320162000c29900020962038c00f002e07f401c406b8a5607f2034c28b2015017e15882430ba21a3a002c00505dd016e002891280b300144794057800a24fa028c0051241013e002892e809b00145ab404b800a2412023c00511c1010e002896c808300144d84039800a22d201ac005119500b60028940805300145c2401d800a250a00dc00515e900660028176802f00141e2400f800a023a005c00502ee2482002c00b006a012c00c8469000a006c00b8057002e0064002800f00360e0c234844d00723d9423a837f14ae1be437e85250d1635ec36b85391e721a5407380970b8a081c17682f5003a107c1eb4017800a003c00b80468037001400c8469008e003c30d801700522352002c01908d2011c007844d0c3600e40028035005a074c0218415009a261200cc047001e00e401a890b132a2c847b28a61002f074c20a805a801f001400b804700a211a400c890901b63bac52f800f00bd0066210801700a2011c0278059003211a422780051dde11cc03486f71af229440848040803311a400d84210031016602382ab00a211a400b844f000a074c112801b0aa210542ed8d9108e6374c04b8192809f011c0288469002e001401a8043084223ec027805915b601a2028c047002e113c002803512162c8c2108043031229840278aec802f00e44c98421007201ac1558035132a11a400284770dee35e44c28051129e08a410c817f026a086c518801680d700e44c3404d809a0dac2af81c903d6253a034c1491dde296202fc0cf02e60214207804d15d5016e00281d3044a0a9c0f28f46809b))) (q (q (ReplayFast.packedGroup 5 0xa2000c0770106000400583b500ae01f401c802d00aa001a000c0190002002445640018032052447e8083024a0034235801900e6000402b80bd124a14ac1518191168e025c00888ed007a2312006c019124e003404488ed01060214039800100ae007c45683c108aa2362006c083124a015c0398001001222b41e887350d3214ac0c8806b001a3eac47e809701ce008400a81a312190086041807300a605740118a02803f02143f740178106144a00ac0830479004600b80470001003e03b808a800f01dc6ab4005876a002c00e80550072016c0168c988007003c0038003000a004401b85c3022e006c01a4011800a006c08b801e801f006c0078055003d003e0018ea3006e170c003801b00e9001e00d8003098a00ec0e580810022018c03f807300b63a9c6ea8303002a01442648d5b1a9e343c67f8e4900ca1a9c34f802b005e32f472a8cd68007006c00380330042001403d83db008a003c0288115000601740338e36801f00cc0418c9d1aae013c00e8d4f00ae0ccc018858b00d9001e0418007060a012403d83db18f2000c0288071004e3582003c005004a001c08a8c96800f003c0038339070e008402140259a9e020c02f400f8106003c02f8048801f01cc753400580e601f403c800519d62fcc02c804b007e3394673800f18e50016002834f0692339400d8ce9008200946734005803601f46398bf319d200140268ce519ce01bc03f8b4a80f3006c674402599d200942e18037023a334a012cbf319d231cc002803f19ca33ac012807a80e30fbc1f58ce880070914001848c80bf139c0094035806a353a02dc00b011d011e0d688ac806b011c0468d3e806300c402d801b00ee354c0268d5a804b009401a40318062016e03b8ca4806301dc01880050036356a018c07300b600c46268c27097e09e2018c05b00be024403c8dd5071e0e34392806f00e200c2048c3870085017e03b8d44806334046678d631a22359466c80310e0a00ba02dc05b191e2ecc02f8ca100f30e1c6f3405f80be181464d4071870e0f1a02fc0791949016e00d803f00ee356a019c03300be355c02d8d3e809301c469f80491939023e03f833a80cf01fc0334047808e01046ab408d80963502016c013004e063a007c00f0059022e29a802c8087010c01640898a2200b2001c00300590216325802c81070e94016407f88f600b203ec3a1005901ee086807b022231ca03dc11b022a334a03cc481005901ce1ce802c8027144c009850c80df1c840038ea680cb357c6aa804b1ad1017e01f80051a8100ce02f8c9c804f144c0098d98800300040a0891c803711fc0164009801204fc09e801a804b) (ReplayFast.packedGroup 2 0x4609280108027006c6944003802613a400f80170006022c26680611d46069c16382731cbe01a2005c01b00e6002c00a807d003a01540928077197a16b464e40078072006c003400580aa006c03b8cbc8003000404180048027020c009401d803a000200fc083004d005604e8000801b020c4d5400b8106)) (q (ReplayFast.packedGroup 1 0x7402a800f000e021c0d480770025000603e8001048a106c00e800f0002002c122841b003a01cc09285ad00ee001c002800300210006005807d0001) (ReplayFast.packedGroup 0 0x320004004800d00fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26375 : (runProg 6 (evenMask 217) (s26375,get4 s26375 0) p26375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h60 h64 h72 h76 h79 h80 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s26375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4380 u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1172 u24 24),(R (R Z5351 u20 20) u26 26),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2230,Z6428,Z2230,Z2230⟩,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4616,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1472 29),Z5472,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u80 Z2480 80),(R Z6822 u24 24),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3372⟩,⟨⟨(R u79 Z550 79),(R (R Z4829 u26 26) u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1756 106),(R Z5613 u26 26),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2651 u20 20),Z7552,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3763⟩,⟨⟨Z968,Z5113,Z968,Z968⟩,⟨Z1969,Z5805,Z1969,Z1969⟩,Z2831,Z4136⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4456 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1200,(R Z5376 u20 20),Z1200,Z1200⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6536,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,(R Z3181 u64 64)⟩,⟨⟨Z267,Z4732,Z267,Z267⟩,⟨(R u29 Z1509 29),(R (R Z5509 u26 26) u27 27),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),Z6875,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3495⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4854 u32 32) u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1826,(R Z5649 u26 26),Z1826,Z1826⟩,⟨(R u113 Z2726 113),(R Z7667 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3854⟩,⟨⟨Z1025,(R Z5136 u27 27),Z1025,Z1025⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5960,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R u104 Z2876 104),Z4171⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4515 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,(R Z5419 u27 27),Z1254,Z1254⟩,⟨(R u109 Z2322 109),Z6632,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3242⟩,⟨⟨Z303,(R (R (R Z4786 u20 20) u26 26) u72 72),Z303,Z303⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5536 u32 32),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2552 113),(R Z7030 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4896 u72 72),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u104 Z1855 104),(R Z5694 u27 27),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2771,(R Z7758 u64 64),Z2771,Z2771⟩,Z3884⟩,⟨⟨(R u93 Z1082 93),Z5178,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z2165 106),Z6076,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u113 Z2939 113),(R (R Z4270 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4550 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1358,(R Z5442 u26 26),Z1358,Z1358⟩,⟨(R u109 Z2363 109),Z6704,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3314⟩,⟨⟨(R u65 Z446 65),(R Z4808 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5586,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),(R Z7336 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3674⟩,⟨⟨Z922,Z5088,Z922,Z922⟩,⟨(R u109 Z1906 109),(R Z5721 u32 32),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2796,(R Z7832 u64 64),Z2796,Z2796⟩,(R Z4027 u72 72)⟩,⟨⟨Z1133,(R Z5325 u20 20),Z1133,Z1133⟩,⟨(R u106 Z2185 106),Z6244,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3016,(R Z4326 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4416,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1179,(R (R Z5357 u20 20) u27 27),Z1179,Z1179⟩,⟨(R Z2237 u111 111),Z6444,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u60 (R u28 Z3068 28) 60)⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4687,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1484 93),Z5479,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),Z6839,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3395⟩,⟨⟨(R u79 Z557 79),(R (R Z4836 u26 26) u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1789,(R Z5620 u26 26),Z1789,Z1789⟩,⟨Z2670,(R Z7573 u24 24),Z2670,Z2670⟩,Z3769⟩,⟨⟨Z979,(R Z5117 u26 26),Z979,Z979⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5810,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z2840,(R Z4144 u27 27)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4468 u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1232,(R Z5381 u20 20),Z1232,Z1232⟩,⟨(R u106 Z2279 106),Z6560,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3196⟩,⟨⟨Z283,(R (R Z4755 u26 26) u72 72),Z283,Z283⟩,⟨(R u93 Z1529 93),(R Z5515 u26 26),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2524 49),(R Z6882 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩,⟨⟨(R Z693 u16 16),(R Z4859 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1833,(R (R Z5657 u27 27) u32 32),Z1833,Z1833⟩,⟨Z2746,(R (R Z7672 u24 24) u64 64),Z2746,Z2746⟩,Z3868⟩,⟨⟨Z1034,(R Z5142 u32 32),Z1034,Z1034⟩,⟨(R u104 Z2070 104),(R Z5984 u24 24),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u104 Z2880 104),Z4176⟩⟩,⟨⟨⟨Z87,(R Z4520 u32 32),Z87,Z87⟩,⟨(R u93 Z1292 93),Z5426,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2329,Z6648,Z2329,Z2329⟩,Z3292⟩,⟨⟨(R u103 Z342 103),(R (R Z4793 u20 20) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1592 93),(R Z5541 u32 32),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2556 113),(R Z7114 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4903 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1860,(R Z5700 u27 27),Z1860,Z1860⟩,⟨Z2776,(R Z7767 u64 64),Z2776,Z2776⟩,(R Z3980 u72 72)⟩,⟨⟨Z1114,Z5183,Z1114,Z1114⟩,⟨(R u106 Z2172 106),Z6148,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z2979,(R Z4279 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4567,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1402,(R Z5449 u27 27),Z1402,Z1402⟩,⟨(R u45 Z2385 45),(R Z6747 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3318⟩,⟨⟨(R u12 Z460 12),(R (R Z4813 u26 26) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5593 u26 26) u27 27),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7382 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3716⟩,⟨⟨Z926,Z5093,Z926,Z926⟩,⟨Z1943,(R Z5739 u32 32),Z1943,Z1943⟩,⟨(R u103 Z2816 103),(R Z7841 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R Z4035 u72 72)⟩,⟨⟨Z1139,(R Z5330 u20 20),Z1139,Z1139⟩,⟨Z2189,Z6260,Z2189,Z2189⟩,Z3042,Z4335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4432 u26 26),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1187,(R (R Z5363 u20 20) u32 32),Z1187,Z1187⟩,⟨Z2247,(R Z6468 u24 24),Z2247,Z2247⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u65 Z226 65),Z4701,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1489 93),Z5497,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R Z6847 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3434⟩,⟨⟨(R u12 Z569 12),(R (R Z4843 u27 27) u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u103 Z1808 103),(R Z5638 u26 26),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2677,Z7618,Z2677,Z2677⟩,Z3810⟩,⟨⟨Z985,(R Z5123 u26 26),Z985,Z985⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5858,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),Z4151⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4476 u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1240,(R Z5403 u20 20),Z1240,Z1240⟩,⟨(R u45 Z2299 45),(R Z6568 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3208⟩,⟨⟨Z293,(R Z4759 u72 72),Z293,Z293⟩,⟨(R u93 Z1533 93),(R Z5520 u26 26),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2528 49),(R Z6977 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3528⟩,⟨⟨(R u80 Z712 80),(R Z4872 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1844 u40 40),(R (R Z5662 u27 27) u32 32),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2753,(R (R Z7681 u24 24) u64 64),Z2753,Z2753⟩,Z3876⟩,⟨⟨(R Z1039 u92 92),Z5152,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u45 Z2096 45),Z6008,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2884,Z4185⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4535 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,(R (R Z5431 u26 26) u27 27),Z1341,Z1341⟩,⟨(R u45 Z2337 45),Z6664,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3299⟩,⟨⟨Z354,(R (R Z4798 u20 20) u72 72),Z354,Z354⟩,⟨(R u80 Z1640 80),Z5558,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2575,Z7165,Z2575,Z2575⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5076 u20 20) u27 27),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1864,(R Z5707 u27 27),Z1864,Z1864⟩,⟨Z2780,Z7789,Z2780,Z2780⟩,(R (R Z4000 u26 26) u72 72)⟩,⟨⟨(R Z1119 u24 24),Z5189,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u106 Z2177 106),(R Z6188 u24 24),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u106 Z2991 106),(R Z4298 u20 20)⟩⟩,⟨⟨⟨Z141,Z4583,Z141,Z141⟩,⟨(R Z1407 u92 92),(R Z5455 u32 32),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6770,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3327⟩,⟨⟨(R u106 Z495 106),(R Z4820 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1736 u42 42),(R (R Z5599 u26 26) u32 32),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2615 113),(R Z7502 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3735⟩,⟨⟨Z932,Z5100,Z932,Z932⟩,⟨(R Z1948 u40 40),(R Z5745 u32 32),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2820,(R Z7848 u64 64),Z2820,Z2820⟩,(R Z4044 u72 72)⟩,⟨⟨Z1144,(R Z5339 u20 20),Z1144,Z1144⟩,⟨Z2210,Z6288,Z2210,Z2210⟩,(R Z3046 u124 124),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4448 u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1196,(R (R Z5369 u20 20) u32 32),Z1196,Z1196⟩,⟨(R u12 Z2251 12),(R Z6484 u24 24),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z249,Z4707,Z249,Z249⟩,⟨(R u93 Z1495 93),Z5502,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z6863,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3456⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z4848 u27 27) u72 72),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1818,(R Z5643 u26 26),Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R Z7646 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3827⟩,⟨⟨Z1018,(R Z5129 u27 27),Z1018,Z1018⟩,⟨(R (R u103 Z2029 103) u111 111),Z5865,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2871,Z4156⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4508 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1250 u72 72),(R Z5410 u20 20),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u45 Z2312 45),Z6588,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z297 u72 72),(R Z4766 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1553,(R Z5527 u27 27),Z1553,Z1553⟩,⟨(R u49 Z2532 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3538⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4890 u72 72),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u104 Z1850 104),(R Z5675 u27 27),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2764,Z7735,Z2764,Z2764⟩,Z3880⟩,⟨⟨(R u29 Z1044 29),Z5160,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6024,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u113 Z2921 113),(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4540 u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1354 u92 92),(R Z5437 u26 26),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2358 109),Z6684,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3306⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z4802 u32 32) u72 72),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u80 Z1652 80),Z5577,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2587 49),Z7278,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3661⟩,⟨⟨(R Z906 u20 20),(R Z5083 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u45 Z1880 45),(R Z5713 u32 32),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2784,Z7825,Z2784,Z2784⟩,(R (R Z4008 u32 32) u72 72)⟩,⟨⟨Z1125,(R Z5317 u20 20),Z1125,Z1125⟩,⟨(R u106 Z2181 106),Z6212,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u60 Z3002 60),(R Z4309 u20 20)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4602,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1411 u92 92),(R Z5462 u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6809,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3335⟩,⟨⟨(R u106 Z505 106),(R Z4825 u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u106 Z1752 106),(R (R Z5606 u26 26) u32 32),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2628,(R Z7510 u24 24),Z2628,Z2628⟩,Z3759⟩,⟨⟨(R (R Z958 u20 20) u27 27),Z5106,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u104 Z1962 104),(R Z5752 u32 32),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u103 Z2827 103),Z4130⟩,⟨⟨Z1148,(R (R Z5343 u20 20) u26 26),Z1148,Z1148⟩,⟨Z2223,(R Z6404 u24 24),Z2223,Z2223⟩,(R Z3050 u124 124),Z4368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4399,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1173 u24 24),(R (R (R Z5352 u20 20) u27 27) u32 32),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2231,Z6432,Z2231,Z2231⟩,(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨(R Z190 u72 72),Z4619,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1474 29),Z5475,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z6823 u24 24),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3385⟩,⟨⟨(R u79 Z551 79),(R (R Z4832 u26 26) u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1761,(R Z5615 u26 26),Z1761,Z1761⟩,⟨Z2661,Z7559,Z2661,Z2661⟩,Z3764⟩,⟨⟨Z969,Z5114,Z969,Z969⟩,⟨Z1970,Z5806,Z1970,Z1970⟩,(R u103 Z2832 103),(R Z4139 u26 26)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4464 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1228,(R Z5377 u20 20),Z1228,Z1228⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6544,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,(R Z3182 u64 64)⟩,⟨⟨Z270,(R (R Z4752 u20 20) u72 72),Z270,Z270⟩,⟨(R u29 Z1510 29),(R (R Z5510 u26 26) u32 32),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2521 113),Z6876,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3496⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4855 u32 32) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1827,(R Z5652 u26 26),Z1827,Z1827⟩,⟨Z2731,(R Z7668 u24 24),Z2731,Z2731⟩,Z3860⟩,⟨⟨Z1027,(R Z5137 u27 27),Z1027,Z1027⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5964,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,Z2877,Z4172⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4516 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),(R Z5420 u32 32),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2323 109),Z6636,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3260 u111 111)⟩,⟨⟨Z306,(R (R (R Z4787 u20 20) u27 27) u72 72),Z306,Z306⟩,⟨(R u93 Z1583 93),(R Z5537 u32 32),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2553 113),(R Z7036 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3620⟩,⟨⟨(R u80 Z819 80),(R Z4897 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u104 Z1856 104),(R Z5696 u27 27),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2773,Z7761,Z2773,Z2773⟩,Z3885⟩,⟨⟨(R u93 Z1083 93),Z5179,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 Z2166 106),Z6080,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z2942,(R (R Z4272 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4551 u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1359 u92 92),(R (R Z5443 u27 27) u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2364 109),(R Z6708 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u65 Z447 65),(R Z4809 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5587 u26 26) u27 27) u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3675⟩,⟨⟨Z923,(R Z5089 u26 26),Z923,Z923⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5723 u32 32),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2802,Z7833,Z2802,Z2802⟩,(R Z4030 u72 72)⟩,⟨⟨Z1134,(R Z5326 u20 20),Z1134,Z1134⟩,⟨(R u106 Z2186 106),(R Z6248 u24 24),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3037,(R Z4328 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4426 u26 26) u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1180,(R (R Z5358 u20 20) u27 27),Z1180,Z1180⟩,⟨(R Z2238 u111 111),(R Z6448 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨(R u1 Z195 1),Z4688,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1485 93),Z5480,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),Z6841,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3397⟩,⟨⟨(R Z562 u76 76),(R (R Z4837 u26 26) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1791 u39 39),(R Z5621 u26 26),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2673,(R (R Z7577 u24 24) u64 64),Z2673,Z2673⟩,Z3774⟩,⟨⟨Z980,(R Z5118 u26 26),Z980,Z980⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5812,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z2841,(R Z4146 u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4470 u27 27) u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1234,(R Z5385 u20 20),Z1234,Z1234⟩,⟨(R (R Z2293 u76 76) u124 124),Z6564,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3198⟩,⟨⟨Z290,(R (R Z4756 u27 27) u72 72),Z290,Z290⟩,⟨(R u93 Z1530 93),(R Z5516 u26 26),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2525 49),Z6966,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3505⟩,⟨⟨(R Z694 u16 16),(R Z4863 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1834,(R (R Z5658 u27 27) u32 32),Z1834,Z1834⟩,⟨Z2748,(R Z7674 u24 24),Z2748,Z2748⟩,Z3873⟩,⟨⟨(R Z1036 u92 92),(R Z5144 u32 32),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u104 Z2073 104),Z5992,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z2881,Z4182⟩⟩,⟨⟨⟨Z88,(R Z4530 u32 32),Z88,Z88⟩,⟨(R u93 Z1293 93),Z5427,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2331 45),(R Z6652 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3293⟩,⟨⟨(R u79 Z343 79),(R (R Z4794 u20 20) u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5553,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2557 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5073 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 Z1861 104),(R Z5701 u27 27),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2777,(R Z7768 u64 64),Z2777,Z2777⟩,(R (R Z3986 u20 20) u72 72)⟩,⟨⟨(R Z1116 u24 24),Z5185,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u106 Z2174 106),(R Z6168 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u106 Z2982 106),(R Z4280 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4568,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1403,(R Z5450 u27 27),Z1403,Z1403⟩,⟨(R u45 Z2394 45),(R Z6752 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3319⟩,⟨⟨(R u12 Z470 12),(R (R Z4814 u27 27) u72 72),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5596 u26 26) u27 27),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7387 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3719⟩,⟨⟨Z927,Z5096,Z927,Z927⟩,⟨(R Z1945 u40 40),(R Z5741 u32 32),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2817,(R Z7842 u64 64),Z2817,Z2817⟩,(R Z4036 u72 72)⟩,⟨⟨Z1140,(R Z5334 u20 20),Z1140,Z1140⟩,⟨Z2197,Z6268,Z2197,Z2197⟩,Z3043,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4435 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1190,(R (R Z5364 u20 20) u32 32),Z1190,Z1190⟩,⟨(R u60 Z2248 60),(R Z6472 u24 24),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z232 65),Z4702,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1490 93),Z5498,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),Z6849,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3451⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z4844 u27 27) u72 72),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u103 Z1809 103),(R Z5639 u26 26),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2679 u124 124),Z7625,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3813⟩,⟨⟨Z986,(R Z5125 u26 26),Z986,Z986⟩,⟨(R u103 Z2016 103),Z5859,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2867,Z4152⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4492 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1242,(R Z5406 u20 20),Z1242,Z1242⟩,⟨(R u45 Z2300 45),Z6576,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3209⟩,⟨⟨(R Z294 u72 72),(R Z4762 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1534 93),(R (R Z5521 u27 27) u32 32),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),(R Z6978 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3531⟩,⟨⟨(R Z722 u77 77),(R Z4874 u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u104 Z1845 104),(R Z5666 u27 27),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2754,(R (R Z7684 u24 24) u64 64),Z2754,Z2754⟩,Z3877⟩,⟨⟨(R Z1040 u92 92),Z5155,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z2107 u42 42),Z6012,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u104 Z2885 104),Z4186⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4536 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1343,(R (R Z5432 u26 26) u32 32),Z1343,Z1343⟩,⟨(R u45 Z2338 45),Z6668,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3300⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4799 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u80 Z1642 80),Z5572,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2576 49),(R Z7187 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5078 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1868,(R Z5708 u32 32),Z1868,Z1868⟩,⟨Z2781,(R Z7790 u64 64),Z2781,Z2781⟩,(R (R Z4002 u27 27) u72 72)⟩,⟨⟨(R Z1121 u24 24),Z5192,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u106 Z2178 106),Z6196,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u106 Z2992 106),(R Z4300 u20 20)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4584,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1408 u92 92),(R Z5458 u32 32),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6778 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3328⟩,⟨⟨Z502,(R Z4821 u72 72),Z502,Z502⟩,⟨(R Z1737 u42 42),(R (R Z5602 u26 26) u32 32),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2616 113),(R Z7503 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3737⟩,⟨⟨Z933,Z5101,Z933,Z933⟩,⟨(R Z1950 u40 40),(R Z5746 u32 32),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u103 Z2821 103),(R Z7852 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R Z4047 u72 72)⟩,⟨⟨Z1145,(R (R (R Z5340 u20 20) u26 26) u27 27),Z1145,Z1145⟩,⟨Z2211,(R Z6292 u64 64),Z2211,Z2211⟩,(R Z3047 u124 124),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4450 u26 26),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1197,(R (R Z5371 u20 20) u32 32),Z1197,Z1197⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6488 u24 24),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,Z3158⟩,⟨⟨Z261,Z4716,Z261,Z261⟩,⟨(R u93 Z1497 93),Z5504,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),Z6864,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3458⟩,⟨⟨(R u12 Z580 12),(R (R Z4849 u32 32) u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1820,(R Z5645 u26 26),Z1820,Z1820⟩,⟨(R u113 Z2713 113),(R (R Z7651 u24 24) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3829⟩,⟨⟨Z1019,(R Z5132 u27 27),Z1019,Z1019⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5868,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u104 Z2872 104),Z4167⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4511 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1251 u72 72),(R Z5411 u20 20),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2314 109),Z6592,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z298,(R Z4767 u72 72),Z298,Z298⟩,⟨(R u29 Z1568 29),(R Z5530 u27 27),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),Z7017,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3540⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4892 u72 72),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u104 Z1851 104),(R Z5676 u27 27),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2768,(R Z7740 u64 64),Z2768,Z2768⟩,Z3881⟩,⟨⟨(R u93 Z1070 93),Z5161,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),(R Z6028 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2927 113),(R Z4256 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4546 u32 32),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1355 u92 92),(R Z5438 u26 26),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6688 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4803 u72 72),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1654 u92 92),Z5579,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2588 49),Z7285,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3665⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5084 u20 20),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R Z1894 u39 39),(R Z5715 u32 32),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2785,(R Z7826 u64 64),Z2785,Z2785⟩,(R Z4012 u72 72)⟩,⟨⟨Z1127,(R Z5318 u20 20),Z1127,Z1127⟩,⟨(R u106 Z2182 106),Z6224,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u60 Z3005 60),Z4316⟩⟩,⟨⟨⟨Z177,Z4607,Z177,Z177⟩,⟨Z1412,(R Z5463 u32 32),Z1412,Z1412⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z6817 u64 64),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3337⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4826 u26 26) u27 27) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u106 Z1753 106),(R (R Z5607 u26 26) u32 32),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u60 Z2639 60),(R (R Z7511 u24 24) u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3760⟩,⟨⟨(R Z959 u20 20),Z5109,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u104 Z1963 104),Z5774,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2828,Z4132⟩,⟨⟨Z1167,(R (R Z5346 u20 20) u26 26),Z1167,Z1167⟩,⟨Z2224,Z6412,Z2224,Z2224⟩,Z3051,(R Z4372 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4402,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1175,(R (R Z5353 u20 20) u27 27),Z1175,Z1175⟩,⟨Z2235,Z6436,Z2235,Z2235⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z191 u76 76),Z4620,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1475 29),Z5476,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2505 49),(R Z6825 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3392⟩,⟨⟨(R u79 Z555 79),(R (R Z4833 u26 26) u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,(R Z5616 u26 26),Z1765,Z1765⟩,⟨Z2664,(R Z7566 u64 64),Z2664,Z2664⟩,Z3765⟩,⟨⟨Z970,(R (R Z5115 u26 26) u27 27),Z970,Z970⟩,⟨Z1975,Z5807,Z1975,Z1975⟩,(R u103 Z2833 103),(R Z4140 u26 26)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4465 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1229,(R Z5378 u20 20),Z1229,Z1229⟩,⟨(R u106 Z2269 106),Z6548,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3183⟩,⟨⟨Z281,(R Z4753 u72 72),Z281,Z281⟩,⟨(R u93 Z1527 93),(R Z5511 u26 26),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,(R Z6877 u64 64),Z2522,Z2522⟩,Z3498⟩,⟨⟨Z671,(R (R Z4857 u32 32) u72 72),Z671,Z671⟩,⟨Z1828,(R (R Z5653 u27 27) u32 32),Z1828,Z1828⟩,⟨Z2734,(R Z7669 u24 24),Z2734,Z2734⟩,Z3861⟩,⟨⟨Z1028,(R Z5138 u32 32),Z1028,Z1028⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5968,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,(R u104 Z2878 104),Z4174⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4518 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),Z5422,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2325 109),Z6640,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3261 u111 111)⟩,⟨⟨(R Z321 u15 15),(R (R (R Z4788 u20 20) u32 32) u72 72),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u93 Z1590 93),(R Z5538 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),(R Z7067 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3632⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4899 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u104 Z1857 104),(R Z5697 u27 27),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2774,(R Z7762 u64 64),Z2774,Z2774⟩,(R Z3978 u72 72)⟩,⟨⟨Z1091,Z5181,Z1091,Z1091⟩,⟨(R u106 Z2170 106),(R Z6100 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2946,(R Z4273 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4552 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1400,(R Z5445 u27 27),Z1400,Z1400⟩,⟨(R u109 Z2365 109),(R Z6712 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R Z455 u77 77),(R Z4811 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5589 u26 26) u27 27),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7361 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3677⟩,⟨⟨Z924,(R Z5090 u27 27),Z924,Z924⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5724 u32 32),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2810 u39 39),Z7834,(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R Z4031 u72 72)⟩,⟨⟨Z1135,(R (R Z5327 u20 20) u26 26),Z1135,Z1135⟩,⟨(R u106 Z2187 106),Z6255,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3038,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4427 u26 26) u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1181,(R (R Z5361 u20 20) u27 27),Z1181,Z1181⟩,⟨(R Z2241 u111 111),(R Z6456 u24 24),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u1 Z201 1),Z4691,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1486 93),Z5494,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),Z6842,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3399⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4838 u27 27) u32 32) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u103 Z1796 103),(R Z5623 u26 26),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2675 u124 124),(R Z7596 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3793⟩,⟨⟨Z983,(R Z5121 u26 26),Z983,Z983⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5816,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z4147 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4471 u27 27) u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1236,(R Z5388 u20 20),Z1236,Z1236⟩,⟨(R u45 Z2297 45),(R Z6565 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3206⟩,⟨⟨Z291,(R (R Z4757 u32 32) u72 72),Z291,Z291⟩,⟨(R u93 Z1531 93),(R Z5517 u26 26),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),(R Z6975 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3506⟩,⟨⟨(R Z695 u16 16),(R Z4870 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1838,(R (R Z5659 u27 27) u32 32),Z1838,Z1838⟩,⟨Z2749,(R Z7676 u24 24),Z2749,Z2749⟩,Z3874⟩,⟨⟨(R Z1037 u92 92),(R Z5147 u32 32),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u104 (R Z2082 u72 72) 104),Z5996,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,(R u104 Z2882 104),Z4183⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4531 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1299 93),Z5429,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2332 45),Z6656,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3294⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z4795 u20 20) u72 72),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u93 Z1594 93),Z5555,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),(R Z7157 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5074 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 Z1862 104),(R Z5703 u27 27),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2778,Z7776,Z2778,Z2778⟩,(R Z3992 u72 72)⟩,⟨⟨(R Z1117 u24 24),Z5186,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u106 Z2175 106),Z6172,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u106 Z2989 106),(R Z4294 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1404,(R Z5452 u27 27),Z1404,Z1404⟩,⟨Z2435,(R Z6763 u64 64),Z2435,Z2435⟩,Z3320⟩,⟨⟨Z491,(R (R Z4815 u32 32) u72 72),Z491,Z491⟩,⟨Z1712,(R (R Z5597 u26 26) u27 27),Z1712,Z1712⟩,⟨(R u113 Z2613 113),Z7390,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3722⟩,⟨⟨Z929,Z5097,Z929,Z929⟩,⟨(R Z1946 u40 40),(R Z5742 u32 32),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2818,Z7844,Z2818,Z2818⟩,(R Z4042 u72 72)⟩,⟨⟨Z1142,(R Z5335 u20 20),Z1142,Z1142⟩,⟨Z2198,Z6272,Z2198,Z2198⟩,Z3044,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4436 u26 26),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,(R (R Z5367 u20 20) u32 32),Z1193,Z1193⟩,⟨(R u12 Z2249 12),(R Z6476 u24 24),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z244 u77 77),Z4703,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1492 93),Z5499,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2513 113),Z6850,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3452⟩,⟨⟨(R u12 Z574 12),(R (R Z4845 u27 27) u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u103 Z1810 103),(R Z5641 u26 26),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2680 u124 124),(R Z7643 u24 24),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3825⟩,⟨⟨Z988,(R Z5126 u26 26),Z988,Z988⟩,⟨(R u103 Z2019 103),Z5862,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2868,Z4154⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4496 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1245,(R Z5407 u20 20),Z1245,Z1245⟩,⟨(R u45 Z2303 45),Z6580,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3211⟩,⟨⟨(R Z295 u72 72),(R Z4763 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1535 93),(R Z5523 u27 27),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),(R Z6979 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3533⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4875 u72 72),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1848,(R Z5671 u27 27),Z1848,Z1848⟩,⟨Z2757,(R (R Z7686 u24 24) u64 64),Z2757,Z2757⟩,Z3878⟩,⟨⟨(R Z1041 u92 92),Z5156,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6016,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u104 Z2886 104),Z4187⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4537 u32 32),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1350,(R Z5433 u26 26),Z1350,Z1350⟩,⟨(R u45 Z2339 45),(R Z6672 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3304⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4800 u26 26) u72 72),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u80 Z1646 80),Z5575,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2578 49),(R Z7231 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5079 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1871,(R Z5711 u32 32),Z1871,Z1871⟩,⟨Z2782,(R Z7795 u64 64),Z2782,Z2782⟩,(R (R Z4006 u32 32) u72 72)⟩,⟨⟨Z1122,(R (R Z5314 u20 20) u26 26),Z1122,Z1122⟩,⟨(R u106 Z2179 106),Z6200,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R Z2994 u124 124),(R Z4306 u20 20)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4588,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1409 u92 92),(R Z5459 u32 32),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6794 u24 24),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3331⟩,⟨⟨(R u106 Z503 106),(R Z4822 u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u106 Z1749 106),(R (R Z5603 u26 26) u32 32),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2617 113),(R Z7505 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩,⟨⟨Z934,(R Z5102 u26 26),Z934,Z934⟩,⟨(R u104 Z1951 104),(R Z5748 u32 32),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2822,(R Z4126 u20 20)⟩,⟨⟨Z1146,(R (R (R Z5341 u20 20) u26 26) u32 32),Z1146,Z1146⟩,⟨Z2212,(R Z6356 u24 24),Z2212,Z2212⟩,(R Z3048 u124 124),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4451 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1198,(R (R Z5372 u20 20) u32 32),Z1198,Z1198⟩,⟨(R u60 Z2259 60),(R (R Z6492 u24 24) u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z3179 u64 64)⟩,⟨⟨Z262,Z4720,Z262,Z262⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5505,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2517 113),(R Z6868 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R Z4850 u32 32) u72 72),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1821,(R Z5646 u26 26),Z1821,Z1821⟩,⟨(R u113 Z2714 113),(R Z7654 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3830⟩,⟨⟨Z1021,(R Z5133 u27 27),Z1021,Z1021⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5871,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z2873,Z4168⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4512 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1252 u72 72),(R Z5417 u20 20),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u109 Z2315 109),Z6596,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z299 u72 72),(R (R Z4784 u20 20) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1580 93),(R Z5531 u27 27),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R Z7021 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R Z4893 u72 72),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1853,(R Z5678 u27 27),Z1853,Z1853⟩,⟨Z2769,Z7748,Z2769,Z2769⟩,Z3882⟩,⟨⟨(R u93 Z1076 93),Z5163,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2128 109),(R Z6056 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2933 113),(R Z4258 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4547 u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1356 u92 92),(R Z5439 u26 26),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6696,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z4804 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5580,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),Z7323,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3670⟩,⟨⟨Z920,(R Z5086 u20 20),Z920,Z920⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5719 u32 32),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2786,(R Z7829 u64 64),Z2786,Z2786⟩,(R Z4015 u72 72)⟩,⟨⟨Z1128,(R Z5321 u20 20),Z1128,Z1128⟩,⟨(R u106 Z2183 106),Z6228,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u60 Z3007 60),(R Z4318 u26 26)⟩⟩,⟨⟨⟨Z183,Z4608,Z183,Z183⟩,⟨(R u29 Z1468 29),Z5468,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u104 Z2478 104),(R Z6819 u24 24),(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3351⟩,⟨⟨Z512,(R (R (R Z4827 u26 26) u32 32) u72 72),Z512,Z512⟩,⟨Z1754,(R Z5611 u26 26),Z1754,Z1754⟩,⟨(R u60 Z2642 60),(R Z7530 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3761⟩,⟨⟨(R (R Z960 u20 20) u27 27),Z5110,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u104 Z1964 104),Z5802,(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u103 Z2829 103),Z4134⟩,⟨⟨(R Z1169 u24 24),(R (R Z5347 u20 20) u26 26),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2225,Z6416,Z2225,Z2225⟩,(R u60 Z3055 60),(R Z4374 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4404,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1178,(R (R Z5354 u20 20) u27 27),Z1178,Z1178⟩,⟨(R Z2236 u111 111),Z6440,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4679,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u29 Z1483 29),Z5477,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2506 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3393⟩,⟨⟨(R u79 Z556 79),(R (R Z4834 u26 26) u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1788 u39 39),(R Z5619 u26 26),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2667,(R Z7571 u24 24),Z2667,Z2667⟩,Z3767⟩,⟨⟨Z971,(R (R Z5116 u26 26) u32 32),Z971,Z971⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5809,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z2835,(R Z4143 u27 27)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4467 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1231,(R Z5380 u20 20),Z1231,Z1231⟩,⟨(R u106 Z2270 106),Z6552,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3195⟩,⟨⟨Z282,(R Z4754 u72 72),Z282,Z282⟩,⟨(R u93 Z1528 93),(R Z5512 u26 26),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2523 49),(R Z6880 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩,⟨⟨(R Z692 u16 16),(R (R Z4858 u32 32) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1832,(R (R Z5654 u27 27) u32 32),Z1832,Z1832⟩,⟨Z2736,(R Z7671 u24 24),Z2736,Z2736⟩,Z3866⟩,⟨⟨Z1031,(R Z5139 u32 32),Z1031,Z1031⟩,⟨(R u104 Z2068 104),Z5980,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z2879,Z4175⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4519 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),Z5425,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6644,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z4790 u20 20) u72 72),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5540 u32 32),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2555 113),(R Z7111 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4900 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1859,(R Z5698 u27 27),Z1859,Z1859⟩,⟨Z2775,(R Z7765 u64 64),Z2775,Z2775⟩,(R Z3979 u72 72)⟩,⟨⟨Z1095,Z5182,Z1095,Z1095⟩,⟨(R u106 Z2171 106),(R Z6124 u24 24),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u106 Z2978 106),(R Z4276 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4556,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,(R Z5448 u27 27),Z1401,Z1401⟩,⟨(R u45 Z2383 45),(R Z6730 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3317⟩,⟨⟨Z459,(R Z4812 u72 72),Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5592 u26 26) u27 27),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7369 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3697⟩,⟨⟨Z925,(R Z5091 u32 32),Z925,Z925⟩,⟨Z1924,(R Z5738 u32 32),Z1924,Z1924⟩,⟨Z2815,Z7835,Z2815,Z2815⟩,(R Z4032 u72 72)⟩,⟨⟨Z1137,(R (R Z5328 u20 20) u27 27),Z1137,Z1137⟩,⟨(R u106 Z2188 106),Z6256,(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3041,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4428 u26 26) u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1186,(R (R Z5362 u20 20) u27 27),Z1186,Z1186⟩,⟨Z2242,(R Z6460 u24 24),Z2242,Z2242⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z221 65),Z4692,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1488 93),Z5495,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),Z6843,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3433⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z4840 u27 27) u72 72),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1800,(R Z5624 u26 26),Z1800,Z1800⟩,⟨(R Z2676 u124 124),(R Z7617 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3794⟩,⟨⟨Z984,(R Z5122 u26 26),Z984,Z984⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5855,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z4148 u32 32)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4472 u27 27) u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1238,(R Z5389 u20 20),Z1238,Z1238⟩,⟨(R u45 Z2298 45),(R Z6567 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3207⟩,⟨⟨Z292,(R Z4758 u72 72),Z292,Z292⟩,⟨(R u93 Z1532 93),(R Z5519 u26 26),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2527 49),(R Z6976 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3527⟩,⟨⟨(R u80 Z708 80),(R Z4871 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1840 u40 40),(R (R Z5661 u27 27) u32 32),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2750,(R Z7680 u24 24),Z2750,Z2750⟩,Z3875⟩,⟨⟨Z1038,Z5151,Z1038,Z1038⟩,⟨Z2083,Z6004,Z2083,Z2083⟩,(R u104 Z2883 104),Z4184⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4534 u32 32),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1304,Z5430,Z1304,Z1304⟩,⟨(R u45 Z2333 45),Z6660,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3298⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z4797 u20 20) u72 72),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5557,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2574,Z7158,Z2574,Z2574⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5075 u20 20) u26 26),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 Z1863 104),(R Z5704 u27 27),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2779,(R Z7781 u64 64),Z2779,Z2779⟩,(R (R Z3998 u26 26) u72 72)⟩,⟨⟨(R Z1118 u24 24),Z5188,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u106 Z2176 106),Z6184,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z2990,(R Z4296 u20 20)⟩⟩,⟨⟨⟨Z139,Z4576,Z139,Z139⟩,⟨Z1406,(R Z5453 u27 27),Z1406,Z1406⟩,⟨(R (R Z2456 u40 40) u64 64),Z6766,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3321⟩,⟨⟨(R u106 Z492 106),(R Z4817 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1735,(R (R Z5598 u26 26) u32 32),Z1735,Z1735⟩,⟨(R u113 Z2614 113),(R Z7489 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3733⟩,⟨⟨Z930,Z5098,Z930,Z930⟩,⟨(R Z1947 u40 40),(R Z5743 u32 32),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u103 Z2819 103),Z7846,(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R Z4043 u72 72)⟩,⟨⟨Z1143,(R Z5338 u20 20),Z1143,Z1143⟩,⟨Z2209,Z6284,Z2209,Z2209⟩,Z3045,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4447 u26 26),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1195,(R (R Z5368 u20 20) u32 32),Z1195,Z1195⟩,⟨(R u60 Z2250 60),(R Z6480 u24 24),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z247,Z4704,Z247,Z247⟩,⟨(R u93 Z1493 93),Z5501,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),(R Z6855 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3455⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z4847 u27 27) u72 72),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1815,(R Z5642 u26 26),Z1815,Z1815⟩,⟨(R u49 Z2682 49),(R Z7645 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3826⟩,⟨⟨Z1016,(R (R Z5127 u27 27) u32 32),Z1016,Z1016⟩,⟨(R u103 Z2022 103),Z5864,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u104 Z2869 104),Z4155⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4507 u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1248 u72 72),(R Z5408 u20 20),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u45 Z2306 45),Z6584,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z296 u72 72),(R Z4764 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1536 93),(R Z5526 u27 27),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2531 49),(R Z6980 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3536⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4889 u72 72),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u104 Z1849 104),(R Z5674 u27 27),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2762,Z7734,Z2762,Z2762⟩,Z3879⟩,⟨⟨Z1042,Z5159,Z1042,Z1042⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6020,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u49 Z2895 49),Z4188⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4538 u32 32),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1353,(R Z5434 u26 26),Z1353,Z1353⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6680,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3305⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4801 u27 27) u72 72),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u80 Z1648 80),Z5576,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2579 49),(R Z7277 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3656⟩,⟨⟨Z883,(R Z5082 u20 20),Z883,Z883⟩,⟨(R u45 Z1879 45),(R Z5712 u32 32),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2783,(R Z7822 u64 64),Z2783,Z2783⟩,(R (R Z4007 u32 32) u72 72)⟩,⟨⟨Z1124,(R (R Z5315 u20 20) u27 27),Z1124,Z1124⟩,⟨(R u106 Z2180 106),Z6208,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z2999,(R Z4308 u20 20)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4599,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1410 u92 92),(R Z5460 u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6805 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3333⟩,⟨⟨(R u106 Z504 106),(R Z4824 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1750,(R (R Z5604 u26 26) u32 32),Z1750,Z1750⟩,⟨Z2626,(R Z7506 u24 24),Z2626,Z2626⟩,Z3758⟩,⟨⟨Z936,(R Z5103 u27 27),Z936,Z936⟩,⟨(R u104 Z1961 104),(R Z5749 u32 32),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u103 Z2823 103),(R Z4128 u20 20)⟩,⟨⟨Z1147,(R (R Z5342 u20 20) u26 26),Z1147,Z1147⟩,⟨Z2214,(R Z6400 u64 64),Z2214,Z2214⟩,(R Z3049 u124 124),Z4365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4452 u26 26),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1199,(R Z5373 u20 20),Z1199,Z1199⟩,⟨(R u12 Z2260 12),Z6533,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3180 u64 64)⟩,⟨⟨Z263,Z4731,Z263,Z263⟩,⟨(R u29 Z1508 29),Z5508,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2518 113),(R Z6873 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z4853 u32 32) u72 72),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1822,(R Z5648 u26 26),Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3832⟩,⟨⟨Z1022,(R Z5134 u27 27),Z1022,Z1022⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5956,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R u104 Z2874 104),Z4170⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4514 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1253 u72 72),(R Z5418 u26 26),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u109 Z2316 109),(R Z6600 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3237⟩,⟨⟨Z300,(R (R Z4785 u20 20) u72 72),Z300,Z300⟩,⟨(R u93 Z1581 93),(R Z5533 u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),Z7029,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R Z4894 u72 72),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨Z1854,(R Z5679 u27 27),Z1854,Z1854⟩,⟨Z2770,(R Z7753 u64 64),Z2770,Z2770⟩,Z3883⟩,⟨⟨(R u93 Z1077 93),Z5164,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 Z2164 106),Z6068,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u113 Z2934 113),(R (R Z4262 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4548 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1357 u92 92),(R Z5441 u26 26),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6700 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u65 Z440 65),(R Z4807 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5582,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7334 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3672⟩,⟨⟨Z921,(R Z5087 u20 20),Z921,Z921⟩,⟨(R u109 Z1905 109),(R Z5720 u32 32),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R Z7831 u64 64),Z2787,Z2787⟩,(R Z4016 u72 72)⟩,⟨⟨Z1131,(R Z5322 u20 20),Z1131,Z1131⟩,⟨(R u106 Z2184 106),(R Z6232 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3011,(R Z4320 u26 26)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4615,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1470 29),Z5471,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u104 (R u80 Z2479 80) 104),(R Z6820 u24 24),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,Z3352⟩,⟨⟨(R u12 Z516 12),(R (R Z4828 u26 26) u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u106 Z1755 106),(R Z5612 u26 26),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u60 Z2645 60),(R Z7551 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3762⟩,⟨⟨Z967,Z5111,Z967,Z967⟩,⟨(R u104 Z1966 104),Z5803,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u103 Z2830 103),Z4135⟩,⟨⟨(R Z1170 u24 24),(R (R Z5350 u20 20) u26 26),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2229,Z6424,Z2229,Z2229⟩,(R u60 (R u28 Z3056 28) 60),(R Z4378 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26375 ok26375)
