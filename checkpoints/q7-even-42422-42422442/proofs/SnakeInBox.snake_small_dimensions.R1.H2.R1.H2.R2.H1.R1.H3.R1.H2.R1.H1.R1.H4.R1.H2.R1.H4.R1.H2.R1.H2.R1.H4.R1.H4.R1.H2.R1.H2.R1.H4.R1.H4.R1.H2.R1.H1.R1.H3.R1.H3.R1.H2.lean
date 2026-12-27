import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s9198 : Store4 := (node (node (node (node (node (lf 57349) (lf 66528306077753) (lf 57349) (lf 57349)) (node (lf 1351112876580225036) (lf 3449251) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 57729796874311) (lf 963880277192015936) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827027) (lf 138005084799080) (lf 1827027) (lf 1827027))) (node (node (lf 1237127) (lf 991297) (lf 1237127) (lf 1237127)) (node (lf 12282388631) (lf 6442827804) (lf 12282388631) (lf 12282388631)) (node (lf 1646790) (lf 1117002666804510792) (lf 1646790) (lf 1646790)) (node (lf 6510338135) (lf 108858631045168) (lf 6510338135) (lf 6510338135))) (node (node (lf 1171597) (lf 3490077) (lf 1171597) (lf 1171597)) (node (lf 16980091061) (lf 138546787385374) (lf 16980091061) (lf 16980091061)) (node (lf 53331750395977) (lf 138001863180296) (lf 53331750395977) (lf 53331750395977)) (lf 13282196222757368004680)) (node (node (lf 1269907) (lf 3195205) (lf 1269907) (lf 1269907)) (node (lf 97926090784102505085681668) (lf 136347495432238) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1098999269653364884) (lf 16845176888) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 134706483601589))) (node (node (node (lf 4630585349) (lf 2040054) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349391) (lf 3416479) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259986953) (lf 963882476215304256) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224371956932425629850) (lf 6979715080) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 145140366778374) (lf 8120967233) (lf 145140366778374) (lf 145140366778374)) (node (lf 16577388695) (lf 117653516058652) (lf 16577388695) (lf 16577388695)) (node (lf 1679437) (lf 1117004865827766348) (lf 1679437) (lf 1679437)) (node (lf 6376054815) (lf 107758045757508) (lf 6376054815) (lf 6376054815))) (node (node (lf 14295408787) (lf 3490079) (lf 14295408787) (lf 14295408787)) (node (lf 516151) (lf 963864884029161516) (lf 516151) (lf 516151)) (node (lf 16309199059) (lf 10402594824) (lf 16309199059) (lf 16309199059)) (lf 2072749)) (node (node (lf 85837127663780156267462668) (lf 3244369) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 954875284410613892) (lf 138546787385390) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108007568553951382) (lf 138001863344196) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1135043461982863572))) (node (node (node (lf 13221601413) (lf 2072701) (lf 13221601413) (lf 13221601413)) (node (lf 12282388627) (lf 3383707) (lf 12282388627) (lf 12282388627)) (node (lf 57730333745221) (lf 116554675683392) (lf 57730333745221) (lf 57730333745221)) (node (lf 6241820749) (lf 107759119400968) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217805837) (lf 3227913) (lf 42334217805837) (lf 42334217805837)) (node (lf 11584834534455200006170) (lf 136347495694364) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 13758931085) (lf 9298276023513268551766) (lf 13758931085) (lf 13758931085)) (node (lf 843877) (lf 108858631127110) (lf 843877) (lf 843877))) (node (node (lf 47832447049751) (lf 3424567) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543153) (lf 954857685445673004) (lf 4362543153) (lf 4362543153)) (node (lf 16309182611) (lf 134150821412872) (lf 16309182611) (lf 16309182611)) (lf 9224480056519836713138)) (node (node (lf 1417349) (lf 3408225) (lf 1417349) (lf 1417349)) (node (lf 98531217821732469624815622) (lf 918833286473154612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66526963769431) (lf 108862053679174) (lf 66526963769431) (lf 66526963769431)) (lf 8121147447))) (node (node (node (lf 1006706695) (lf 1024121) (lf 1006706695) (lf 1006706695)) (node (lf 11363716799950764785684) (lf 109964249595968) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 48933703852041) (lf 1135024762163740736) (lf 48933703852041) (lf 48933703852041)) (node (lf 14832804045) (lf 5906235400) (lf 14832804045) (lf 14832804045))) (node (node (lf 13758472325) (lf 3375389) (lf 13758472325) (lf 13758472325)) (node (lf 4094074925) (lf 117653516058654) (lf 4094074925) (lf 4094074925)) (node (lf 1827015) (lf 85222083428360) (lf 1827015) (lf 1827015)) (lf 7852564549)) (node (node (lf 14429905047) (lf 3522875) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 98962489376814) (lf 1614019) (lf 1614019)) (node (lf 102762089264516544363790356) (lf 891797947900542990) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104933028083)) (node (node (lf 3154485291) (lf 3309929) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 100062001102902) (lf 48933166964805) (lf 48933166964805)) (node (lf 66526963769417) (lf 10402594896) (lf 66526963769417) (lf 66526963769417)) (lf 136356019716310)))) (node (node (node (node (lf 873778601320824964) (lf 8121032793) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 11611234445) (lf 3187075) (lf 11611234445) (lf 11611234445)) (node (lf 44535120453641) (lf 109957605818432) (lf 44535120453641) (lf 44535120453641)) (node (lf 1826971) (lf 138005219033192) (lf 1826971) (lf 1826971))) (node (node (lf 1630343) (lf 794689) (lf 1630343) (lf 1630343)) (node (lf 16577388723) (lf 98962489376796) (lf 16577388723) (lf 16577388723)) (node (lf 1646788) (lf 1135017065582428232) (lf 1646788) (lf 1646788)) (node (lf 794719) (lf 6980042800) (lf 794719) (lf 794719))) (node (node (lf 1163404) (lf 3522845) (lf 1163404) (lf 1163404)) (node (lf 4362592303) (lf 94564442816556) (lf 4362592303) (lf 4362592303)) (node (lf 184723389907016) (lf 108862053597192) (lf 184723389907016) (lf 184723389907016)) (lf 1621361843598311496)) (node (node (lf 1269899) (lf 3342661) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 116554675683374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1761367) (lf 891820488761327684) (lf 1761367) (lf 1761367)) (lf 139104933028053))) (node (node (node (lf 4630618117) (lf 2040052) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622125) (lf 3506557) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933703852101) (lf 112156629106752) (lf 48933703852101) (lf 48933703852101)) (node (lf 6510321749) (lf 891820483057057800) (lf 6510321749) (lf 6510321749))) (node (node (lf 145140366778372) (lf 3514795) (lf 145140366778372) (lf 145140366778372)) (node (lf 35737953558581) (lf 6442975260) (lf 35737953558581) (lf 35737953558581)) (node (lf 44535388921925) (lf 1135019264605683788) (lf 44535388921925) (lf 44535388921925)) (node (lf 778271) (lf 107759119499332) (lf 778271) (lf 778271))) (node (node (lf 14295670933) (lf 3375405) (lf 14295670933) (lf 14295670933)) (node (lf 4228243487) (lf 94564442964012) (lf 4228243487) (lf 4228243487)) (node (lf 14295916691) (lf 16845045768) (lf 14295916691) (lf 14295916691)) (lf 1679533)) (node (node (lf 10551960982613777399830) (lf 3424597) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 963869282075672628) (lf 1630279) (lf 1630279)) (node (lf 9076798001593970114710) (lf 107762542248004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1135043461982863540))) (node (node (node (lf 1220741) (lf 1711436585662906428) (lf 1220741) (lf 1220741)) (node (lf 16308953267) (lf 3408255) (lf 16308953267) (lf 16308953267)) (node (lf 48933166948361) (lf 1117009263874179136) (lf 48933166948361) (lf 48933166948361)) (node (lf 6241820701) (lf 108857020432392) (lf 6241820701) (lf 6241820701))) (node (node (lf 11610988683) (lf 3260681) (lf 11610988683) (lf 11610988683)) (node (lf 9224227824150015983770) (lf 138546787385372) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 990904631520952460) (lf 1135043453861691488) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1982658) (lf 108858631192646) (lf 1982658) (lf 1982658))) (node (node (lf 12282159251) (lf 3277113) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238779568176) (lf 963864884700430380) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1744981) (lf 1130512367516958732) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 12081004676) (lf 3514795) (lf 12081004676) (lf 12081004676)) (node (lf 14430052551) (lf 1116991671688233012) (lf 14430052551) (lf 14430052551)) (node (lf 53332287332425) (lf 138001997496390) (lf 53332287332425) (lf 53332287332425)) (lf 7986667575))) (node (node (node (lf 4764803079) (lf 1024097) (lf 4764803079) (lf 4764803079)) (node (lf 16443154581) (lf 109964249792584) (lf 16443154581) (lf 16443154581)) (node (lf 57729796874249) (lf 136347495694400) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980353237) (lf 6979977224) (lf 16980353237) (lf 16980353237))) (node (node (lf 918828891447050372) (lf 3391773) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4094074909) (lf 6442975262) (lf 4094074909) (lf 4094074909)) (node (lf 14966907023) (lf 16844718088) (lf 14966907023) (lf 14966907023)) (lf 7047274567)) (node (node (lf 1228948) (lf 3350935) (lf 1228948) (lf 1228948)) (node (lf 1630403) (lf 100062001020974) (lf 1630403) (lf 1630403)) (node (lf 102762974726248130400518164) (lf 882790749048438804) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905641320661)) (node (node (lf 11611234443) (lf 3285391) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 918834385984782390) (lf 57729259987013) (lf 57729259987013)) (node (lf 12765570287955020955674) (lf 10402725968) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 135805928128694)))) (node (node (node (node (lf 1089541) (lf 16712122612) (lf 1089541) (lf 1089541)) (node (lf 12684992653) (lf 3219847) (lf 12684992653) (lf 12684992653)) (node (lf 57730333745223) (lf 1117002666804314176) (lf 57730333745223) (lf 57730333745223)) (node (lf 1728715) (lf 108856349163528) (lf 1728715) (lf 1728715))) (node (node (lf 1188989884648439812) (lf 8389599329) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12819292311) (lf 100062001020956) (lf 12819292311) (lf 12819292311)) (node (lf 1679563) (lf 954875277631717452) (lf 1679563) (lf 1679563)) (node (lf 6510338079) (lf 891820484265033796) (lf 6510338079) (lf 6510338079))) (node (node (lf 7748434236364146507923) (lf 3359007) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532543) (lf 810742497369554988) (lf 532543) (lf 532543)) (node (lf 5839167571) (lf 138001997414408) (lf 5839167571) (lf 5839167571)) (lf 1621361843598295112)) (node (node (lf 10478164998020038606868) (lf 3162439) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681115941660810297348) (lf 117654187327534) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108007568553951430) (lf 1130512371275055172) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104933028021))) (node (node (node (lf 4630683653) (lf 2072827) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 3539325) (lf 3691421747) (lf 3691421747)) (node (lf 57729796874309) (lf 1117004865827602496) (lf 57729796874309) (lf 57729796874309)) (node (lf 6510321741) (lf 107757508788232) (lf 6510321741) (lf 6510321741))) (node (node (lf 7453250302387237781643) (lf 3178761) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1405189058732695606) (lf 136347495432220) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 44535388872717) (lf 1135023662652194900) (lf 44535388872717) (lf 44535388872717)) (node (lf 1827031) (lf 107759119564868) (lf 1827031) (lf 1827031))) (node (node (lf 954862087049461892) (lf 3457325) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516143) (lf 1116987273641459756) (lf 516143) (lf 516143)) (node (lf 16309215443) (lf 10402725896) (lf 16309215443) (lf 16309215443)) (lf 16913105068)) (node (node (lf 10551960982613777399822) (lf 3359067) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12027664485213765386246) (lf 98962489475124) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332287348821) (lf 138001863475268) (lf 53332287348821) (lf 53332287348821)) (lf 2023543))) (node (node (node (lf 13221666949) (lf 1139548161054572732) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579221) (lf 3506559) (lf 31339638579221) (lf 31339638579221)) (node (lf 57729259970569) (lf 117654187327552) (lf 57729259970569) (lf 57729259970569)) (node (lf 6241755165) (lf 108857557303304) (lf 6241755165) (lf 6241755165))) (node (node (lf 13758472331) (lf 3293449) (lf 13758472331) (lf 13758472331)) (node (lf 4362575925) (lf 94564442800158) (lf 4362575925) (lf 4362575925)) (node (lf 1663175) (lf 85221546491912) (lf 1663175) (lf 1663175)) (node (lf 7852597349) (lf 6980042832) (lf 7852597349) (lf 7852597349))) (node (node (lf 14429642899) (lf 3359035) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 1116987273641721900) (lf 565315) (lf 565315)) (node (lf 64327403610181) (lf 85221547114508) (lf 64327403610181) (lf 64327403610181)) (lf 66528305913909)) (node (node (lf 1499271) (lf 3178857) (lf 1499271) (lf 1499271)) (node (lf 14430036103) (lf 1135006070466150452) (lf 14430036103) (lf 14430036103)) (node (lf 66526963769429) (lf 108862053875782) (lf 66526963769429) (lf 66526963769429)) (lf 136905775538391))) (node (node (node (lf 4764852231) (lf 1024065) (lf 4764852231) (lf 4764852231)) (node (lf 1499191) (lf 6442696732) (lf 1499191) (lf 1499191)) (node (lf 57730333745161) (lf 138546787385408) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980353229) (lf 6980042760) (lf 16980353229) (lf 16980353229))) (node (node (lf 1171471) (lf 3440925) (lf 1171471) (lf 1171471)) (node (lf 8389107765) (lf 136347495432222) (lf 8389107765) (lf 8389107765)) (node (lf 1630351) (lf 16844783624) (lf 1630351) (lf 1630351)) (lf 7986798663)) (node (node (lf 237595) (lf 3408193) (lf 237595) (lf 237595)) (node (lf 1613893) (lf 117653516058670) (lf 1613893) (lf 1613893)) (node (lf 134704470204565) (lf 16845176880) (lf 134704470204565) (lf 134704470204565)) (lf 136905641320629)) (node (node (lf 11068316686594672508940) (lf 3482023) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 40136939708425) (lf 1135007169977778230) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827037) (lf 10402725976) (lf 1827037) (lf 1827037)) (lf 2039929)))) (node (node (node (node (lf 1409359877) (lf 16712122612) (lf 1409359877) (lf 1409359877)) (node (lf 1417357) (lf 3375485) (lf 1417357) (lf 1417357)) (node (lf 48933166964745) (lf 954875276826345536) (lf 48933166964745) (lf 48933166964745)) (node (lf 1663131) (lf 5905973256) (lf 1663131) (lf 1663131))) (node (node (lf 1188989884648439812) (lf 8389402689) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16577454263) (lf 116553870213148) (lf 16577454263) (lf 16577454263)) (node (lf 1663115) (lf 963882476886474828) (lf 1663115) (lf 1663115)) (node (lf 778327) (lf 891820485338775620) (lf 778327) (lf 778327))) (node (node (lf 46732801187861) (lf 3440927) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309023) (lf 819749696624312364) (lf 4228309023) (lf 4228309023)) (node (lf 14430150867) (lf 10402529288) (lf 14430150867) (lf 14430150867)) (lf 2072781)) (node (node (lf 10478164998020038606860) (lf 3342663) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 918844288368394372) (lf 136347495694382) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 999917328870719638) (lf 107762542116932) (lf 999917328870719638) (lf 999917328870719638)) (lf 139104664330421))) (node (node (node (lf 1155205) (lf 2056435) (lf 1155205) (lf 1155205)) (node (lf 16308936883) (lf 3359103) (lf 16308936883) (lf 16308936883)) (node (lf 44535120437257) (lf 963886874261880896) (lf 44535120437257) (lf 44535120437257)) (node (lf 6510321693) (lf 107758045659144) (lf 6510321693) (lf 6510321693))) (node (node (lf 1155085) (lf 3211529) (lf 1155085) (lf 1155085)) (node (lf 417835) (lf 112156629106716) (lf 417835) (lf 417835)) (node (lf 121509793800333) (lf 1135024762163822678) (lf 121509793800333) (lf 121509793800333)) (node (lf 12986944728738600517712) (lf 108857557385286) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1237015) (lf 3424565) (lf 1237015) (lf 1237015)) (node (lf 516127) (lf 918828888426643500) (lf 516127) (lf 516127)) (node (lf 14430134419) (lf 16845176840) (lf 14430134419) (lf 14430134419)) (lf 16577896691)) (node (node (lf 1482925) (lf 3318163) (lf 1482925) (lf 1482925)) (node (lf 12027736542807803314182) (lf 1116991671687970868) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332287348809) (lf 1098986071620747332) (lf 53332287348809) (lf 53332287348809)) (lf 8121147479))) (node (node (node (lf 1613957) (lf 210014640521278) (lf 1613957) (lf 1613957)) (node (lf 11363464596172608782356) (lf 3539327) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 57730333810761) (lf 1117010363385823296) (lf 57730333810761) (lf 57730333810761)) (node (lf 8389369885) (lf 108858631045128) (lf 8389369885) (lf 8389369885))) (node (node (lf 11610988677) (lf 3326217) (lf 11610988677) (lf 11610988677)) (node (lf 4362575917) (lf 6442827806) (lf 4362575917) (lf 4362575917)) (node (lf 13624729743) (lf 85221680726024) (lf 13624729743) (lf 13624729743)) (lf 7047258181)) (node (node (lf 14429642887) (lf 3391803) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 1135001672419639340) (lf 581699) (lf 581699)) (node (lf 48933972254741) (lf 85221547245580) (lf 48933972254741) (lf 48933972254741)) (lf 68727329169461)) (node (node (lf 1491078) (lf 3211625) (lf 1491078) (lf 1491078)) (node (lf 1646665) (lf 963870381587300406) (lf 1646665) (lf 1646665)) (node (lf 66526426865737) (lf 138001997692998) (lf 66526426865737) (lf 66526426865737)) (lf 136905775538359))) (node (node (node (lf 1171591) (lf 991329) (lf 1171591) (lf 1171591)) (node (lf 93696104730989123407855638) (lf 94564442800156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 13490503876) (lf 1135043453861691456) (lf 13490503876) (lf 13490503876)) (node (lf 138553297895628) (lf 108857557303344) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 1171595) (lf 3473693) (lf 1171595) (lf 1171595)) (node (lf 4094009373) (lf 112156629106718) (lf 4094009373) (lf 4094009373)) (node (lf 122059348295822) (lf 107762541953032) (lf 122059348295822) (lf 122059348295822)) (lf 1621353597059760200)) (node (node (lf 253979) (lf 3547567) (lf 253979) (lf 253979)) (node (lf 46734412161093) (lf 6442975278) (lf 46734412161093) (lf 46734412161093)) (node (lf 1098999269653364932) (lf 107762541953080) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139104664576213)) (node (node (lf 11068316686594672508940) (lf 3252619) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 48933703852103) (lf 954873077803057216) (lf 48933703852103) (lf 48933703852103)) (node (lf 1810635) (lf 16845176920) (lf 1810635) (lf 1810635)) (lf 66528440393785)))))
set_option maxRecDepth 524288 in
private def p9198 : Prog := (q (q (ReplayFast.packedGroup 6 0x6c013816d0681009e00d80eb01ba047c013833d0676083c06882990365009e0c1801b836206340b680d503620d741b0801b06da0024013822d04660ef4129801b041e03bc07681bd02c60e0c04e81fa81ab06c400d81fd01aa06f40b6838306da064c004816304fa009a06ac1fd03620d8400d816d06da002406a838103fe0e0c0c9816301ad0356004820f041a07ac0f4806f02a6009c117826101aa04a40e641b1821206ec00d80ef038a099a0c9c20f03f10636083837e830f044c1bf4183869e04141bf8109069505b610780d9036505861dc81ae819303240b0400f817e003a086c38f021a0e720b3c1ad02cd03ee1c780fb0739023e047816c830304541d440fd83020eb407e83b281f703ec1ca4181821204541d2417b831a062c1834179843e0c120bac30102f20c5a01cc039000505b60f0827a82d30c341668011055905961d783b502120e620aac155062e05d4187415d82ba0c4c0b9830482bb05e40ba82fe82ab05c40b68312829f076c0d9414b808e025c0324133811a04ca098c13105e902560468051818e014203ec05d00be0a72034c05d00fa025403440638192018a0a1c1f5029a059209fc387071204141c2413b83ea06ca099c079017202c205ec0bd0425018e0d38062826302ac17e412783c6081a07bc221056103960f1820a812b02540c3407d817201f2060c1d3041501f611c823f04aa0934057807c813f074c103405980b206b413740658176064c02380648033031c00c4097847a093c04b405180a206a404f814b00d502b60d580cf00d5026e067809a80ab03cc0d6805480c707cc10b403f818200fa01dc06300760c72031c21d00c502a6165807f84420b52039c22105cd0096012807c803f05340fa81dd003d018e10c831a80c307b410b405581c2059a020c22100560b5201dc221066500ae0f2820a805301fc012c24d047d007e04781d0803b06a4036401980a206a40354015829e0152008c0bf0021004e00b8072802306540b4400f832a02a40b4400d83ee06ca005c00f010e01ca003c01502b900060008347000e0cdc1a4802b069a045c0068343024200740dd80ad01de060c19f40078002010401540018016000407b80ad0026000400580f7015a0dac089837c80030004005801101b6001a008c01106d6002403183750036021c007803b025200a2008c06300220392006c0db0016001e00780608003002c0078001000b036c03040018016003400080050012001c09981bb027604c41ad8087024e0dbc1af81b90301003600681bf06e10036007800d045e009400d801900820d62006c06304c204fc00683bb0252007a09fc121015904ee031801e8267018c1b180e58262007e043803a8017002c00f817b0046002a053c01f027d018603080630046000a04dc1ab00d9013612e80d28057002c015801f066d00ae005802b00460d0a015c0eb007a05ea014c025045e098401580e280170184031828500160d341b5835706f604b408781430051002e005804d068e045c1a4404d823a046c1bc4013822a070a006c1bf06c5002e006800b06aa01840318379050a0d9c0e78132801b0d24005c06100c6002c0068285067d0036101813b0051002e10181b700c200340e080e504ee09e4130823500520cd419c800b014e05540a983510026026c026400d801a09dc0d8400d837601840318261001a06c413c823500520d0c19c801301b6000a0e7c263038b08dc01441c3823a0d9a0dfc1bb050505a601880668097012c02d4127813601ca03fc0b7011601fa02ac1ad00aa05a203fc07900fd00fe0f28214805b049c01f802c806f00dc0198002829709441234045829601120b0c1f3011a096410b415f81720644018804700d1039e0b0815f002a039a06bc02704ca035a0dac01f00ed061e12a824b00fd04ee11a8279036104de09b813a8287050c12b8230830b012c1394183877a06120bdc183030e04fa0aec15d01d104ae095817a830b09d40c24181836a08040e0413380160602092c125026506c60e281b1038506160db81be830304b41dd40f18416073c10440e18302061409f406580ba0192036c05f00d9019e02e806680d3017403440d581aa0382035c05f00d5035e06b80f0801b0444006424384be090a11bc25b046d093e140824e81630a24058417b852205ea12bc27f04d105ee136817a8163095c058427b841e0efa022c0610089074610781d081d303640744215841a0852073c0d901cd055e011807681cb04440ab400d801a03920abc00d04f60edc072c0d5036e055a054c28f01a5029e06a80e4804300840548076813b0274053413b8276062212ac29104aa02c213ec23704b6099c07640ad81b2004409880e6814f034405640a38146029c059402b83620a0a014c029000200aa0dcc0ef077a09d20aac0d50372055407240ed81ae03b2137c14702d1055e0ab80e4846b09bc11a424d84fa093212cc2970162097c12c4251850209421dfc14903a10a0e00d828281df035c077428381ae03bc012826584ca0a0c116426b850209aa071c0d501c50ef61418264877703540db810d01c509ee0db81110381094e13d8252850b036400b8002805b018c0164261850a09821dcc23b04e10ede130828504ed0a3e12e823b851208ea139c14702c109161488244849309cc124424185220a3a115c22b0481) (ReplayFast.packedGroup 6 0x7e00882d6803b0044155401980220c8a007c0110639002e008800305560c5415d800b00320be2005c01105da009415d82df019600ec0d4831d032e02ec017809e800700440018025043a0acc1608011004a0bd4062832f065a019411c8245003a00f407d400380220094001821d065606640e5800a800700440128031018a087417a832f0582000c00882f5003e01a417e400380220094022807505d2000c00782d6800700b4038800280630044012821d0565009e013803f006203f408783ac8063046c0c0402b80220884190401f802204c2005c01300160492006c00d0411004611180110076071c01580110062007c0284031843e00ac00880f300760af401881c902d208e4122809b015a00f402781470336015403580e68063004415e81a3055a021c01580f300da014c0328239048a026c01e80d100aa05e2008c01101aa0822008c02b0022071c0184011844600ac018801f05ba0c2406682b900be0aa40e482eb059201e405c80110472095404680dd05ed00c610d80da8057088c031802b014a011c0e38087017e00c4008823f049a016403c80808057018c015822300c600cc0e480408067018c01980a50342058c0248179039203bc03381c7010d019e0c780ec8067018c0728063038e018c0338033008f0724077403380ce029402e806d028a058c0aa808701be068410f82ef008e00cc0af406d843e0c4a033c06301ba06d407d4063807603c401c4033847208f411d826b04e2056409581ae805f0a1c1458245045601b40178066805b00cc016405380ca08e4122804f01590116029804480c3040c1d9401f803e0184111802b01e9018611180f3003f007c111807300c6018406c803a80c301840e4803a80c305ec04381a5043e05a411c823b00c209c40ae80eb060901ce111821f0579018e03180730446027407a407380c601cc1148227038e0cc2039c063062e08940e3831880c7007c0e3803a80b3087c11182e080a3087c177404982ea05c40b78304804f009c01fc03f01c603f201fc10b022e04641c84029873605940828392804f04341cc40258392071c012803f0056009c15d830b055602c405f8011047208fc12682df019e017c03c802904a900fe0e3803f004b0b2c01282ce807f00fc0e382ed004a0bc201fc03f0092049c0f681c7022a02cc03e8051062a0be416f80b900f20322028c025057e0c9c04a82fa8093071c05c803f00920144188830b05f20234155815f008e08f412780c10131014602480b9004a0bec19280ab011a052c157404981ba00fe054803f00a2012415d807d05be0be4063831b035607c4070806280a3071c013404980920b9c11082df009301cc024831b023e071c194404980a2088406682bb038e0162022c0910092011202cc30b035601ec11c8241042e07b40f78059062901ce158822105550146028803f807e0bb2028c1c7004e0c6c188830b055607540af8047047a09ac06b83030083004c0914027804a009a01fc22105e500a60578080804b0094014807300820b6401f817d02fe055c053807680830b6c1618073054202dc04680ab008202cc171815f008e025a020c2db0156023417281f300a20ada014c22101ba0b9a012c025005201041624029804a00a4151802b01ed009603f8025058e0a7c11082d500ba02ac04680b501860ad403482d301660b4403282390476091412a825d01360224069402580fe022c03c802500fa044203fc113023e00a416280f900fd047e08f822101ba0b5208fc0c3001f022c0074115801a049a089c22101ba0ac2012c0b70049044602682a480f70044155402d80f600b2058c2cb00620aaa031c293042d0066031801880d30234058400f80f2003a012c031004a0042007c195006201a4007404d811602ac046804c81fb0eac1da81130735037600680dd040903ee005804281f30794006820481eb086c18c40f3843e0c5a031c249052a018a077c223043e0b32076c01102820582075c141035d03460a080d081c3033409940a38012028a035c1df0071018606780f3035a0914120806d00d600f402780e100c205aa052c21f0559015e02b80a48037035400d40d1831e05cc06840e3823a04441c640d98336036206fc18f03160a9a06ec1d90071019e05d8066813f003404f40db84460c6204fc09f0425006e00d8204803f007c01c40b381aa049a052c0f502cd00ee01d82230076086c10f831e809b031403c80b7009900a601880290021028605280a10165028e0428083014501a605f80688193069c064409381260742058c1f300a10136058804c812b02ac04a40d983ce061206bc17701be06440ad401b8036053a06ac01b0275003600d800c806f006c01b4039803606ca001c01b000500d600d80350071021e10f82230619009e11083288037021c111801b004e0a62017c03d005e010a068c16100c902760ce803e810f009c00d829a804f009c06c80db01fa041c08e8113074d009e06c8087004e03e40828390804f036c06c8026810f036c06c80fa804f0e2c08883968037036c06c811e801300240b6801b004e061c1a74027822a04441a5401b86820db408e83688013006c01383730036009c004816d06c90026013801b06ee02741068009025204b40e6808706a500260db8009039e038a013c20f004d027600d820f068a009e06d81b28037)) (q (ReplayFast.packedGroup 3 0x640158211001a0044000800f008a01bc00f815701160484001801880030044020805d001e00b401f80450002013400f400b8016006c00a8395003604041ce401b8016005408b80ff072d005608d811900c1002e0148165023a041c1d84003827e000c1cf811d0741000e08381090745000603780110076000400d800a8003072c0008033003a06540178011001e00f40eb806504860a3405e400183960044001803b0036067c01c81ad041e07d40a68143002a015c01b8001026e010a008c0110049011600882e880830044159403f80220bf201ec011062100ce008830a80630044181402f80220bb2016c01105e9) (q (ReplayFast.packedGroup 1 0x4e40c44007802e03a40038013011e00840254007802e03a40a480090106028c04280930142001c02d4001804e048c00040038242002c000c031043a) (ReplayFast.packedGroup 0 0x180010012005c002813d0086055c0118039026a001c01a812f02a2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9198 : (runProg 5 (evenMask 217) (s9198,get4 s9198 0) p9198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h63 h64 h72 h76 h80 h84 h92 h103 h108 h116 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u84 (R u76 (R u72 Z184 72) 76) 84)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u88 := (R u120 (R u84 (R u72 Z1246 72) 84) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u104 := (R u120 (R u103 (R u72 Z2066 72) 103) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u83 := (R (R (R (R u84 (R Z1040 u68 68) 84) u88 88) u92 92) u116 116)
  have u82 := (R (R (R (R u84 (R Z1041 u68 68) 84) u88 88) u92 92) u116 116)
  have u119 := (R (R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120) u128 128)
  have u118 := (R (R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120) u128 128)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u18 := (R u82 Z883 82)
  have u114 := (R u118 (R u113 (R u82 Z2555 82) 113) 118)
  have u115 := (R u119 (R u113 (R u83 Z2614 83) 113) 119)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u87 := (R u120 (R u119 (R u103 Z2823 103) 119) 120)
  have good : Claims4 f s9198 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z3067,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1120 u18 18) u54 54),Z3861,(R (R Z1120 u18 18) u54 54),(R (R Z1120 u18 18) u54 54)⟩,⟨Z1824,(R Z5711 u96 96),Z1824,Z1824⟩,⟨(R u109 Z2318 109),(R Z6664 u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u83 (R u65 Z128 65) 83),(R u64 (R u63 Z3271 63) 64),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u83 Z1400 83),(R (R (R Z5110 u78 78) u87 87) u112 112),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R Z5780 u112 112),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u45 Z2383 45),(R (R Z7654 u88 88) u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3456,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5305 u79 79) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2041,(R Z5992 u68 68),Z2041,Z2041⟩,(R Z2652 u20 20)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3633,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1734,(R (R Z5539 u87 87) u96 96),Z1734,Z1734⟩,⟨(R Z2185 u108 108),(R (R Z6512 u92 92) u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2982⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z3103 u92 92) u108 108) u116 116) u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1151,Z3875,Z1151,Z1151⟩,⟨Z1828,(R Z5719 u96 96),Z1828,Z1828⟩,⟨(R u109 Z2328 109),(R (R (R Z6823 u68 68) u88 88) u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R u64 Z3283 64),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u83 Z1406 83),(R (R Z5142 u78 78) u96 96),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z1924,(R Z5808 u112 112),Z1924,Z1924⟩,⟨(R u45 Z2395 45),(R (R Z7741 u104 104) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u76 Z489 76),Z3465,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5458 u96 96),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2115 109),(R (R Z6002 u68 68) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u120 (R u118 Z2775 118) 120)⟩,⟨⟨Z696,Z3691,Z696,Z696⟩,⟨(R Z1763 u114 114),(R (R Z5579 u87 87) u112 112),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2238 u108 108),(R Z6544 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z2993 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3158,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1292 93),Z3881,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1832,(R (R Z5733 u96 96) u112 112),Z1832,Z1832⟩,⟨(R u45 Z2334 45),(R (R Z6842 u68 68) u116 116),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z267,Z3353,Z267,Z267⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5184 u78 78) u112 112),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u118 Z1969 118),Z5860,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 Z2490 49),(R (R Z7770 u104 104) u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z531,Z3575,Z531,Z531⟩,⟨(R u64 Z1624 64),(R Z5489 u112 112),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2128 109),(R Z6018 u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2942⟩,⟨⟨(R u84 (R u82 Z921 82) 84),Z3759,(R u84 (R u82 Z921 82) 84),(R u84 (R u82 Z921 82) 84)⟩,⟨Z1789,(R Z5620 u112 112),Z1789,Z1789⟩,⟨Z2248,(R Z6570 u104 104),Z2248,Z2248⟩,(R u63 Z3006 63)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 (R u63 Z3265 63) 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1332 u18 18),(R Z4516 u96 96),(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨Z1836,(R Z5741 u96 96),Z1836,Z1836⟩,⟨(R u109 Z2360 109),(R (R (R Z6856 u68 68) u104 104) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3451,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1505 29),(R (R Z5262 u79 79) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u119 (R u103 Z2020 103) 119),(R Z5962 u68 68),(R u119 (R u103 Z2020 103) 119),(R u119 (R u103 Z2020 103) 119)⟩,(R u49 Z2530 49)⟩,⟨⟨(R u76 Z548 76),Z3596,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5516 u87 87) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2158,Z6134,Z2158,Z2158⟩,Z2973⟩,⟨⟨(R u29 Z1044 29),Z3799,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,(R (R Z5658 u96 96) u112 112),Z1820,Z1820⟩,⟨Z2259,(R (R Z6602 u104 104) u108 108),Z2259,Z2259⟩,(R (R Z3046 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u64 Z3069 64),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1127 82),Z3866,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1825,(R (R Z5712 u96 96) u112 112),Z1825,Z1825⟩,⟨(R u109 Z2321 109),(R Z6668 u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u83 (R u65 Z130 65) 83),(R u64 (R u63 Z3274 63) 64),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z1401 83),(R (R Z5122 u78 78) u112 112),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R Z5781 u112 112),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z7667 u88 88) u108 108) u116 116),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R (R (R u72 (R Z402 u68 68) 72) u88 88) u104 104),Z3458,(R (R (R u72 (R Z402 u68 68) 72) u88 88) u104 104),(R (R (R u72 (R Z402 u68 68) 72) u88 88) u104 104)⟩,⟨(R u29 Z1555 29),(R (R Z5426 u87 87) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z5994 u68 68),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,(R (R Z2653 u20 20) u56 56)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3641,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1735,(R (R Z5567 u87 87) u112 112),Z1735,Z1735⟩,⟨Z2189,Z6534,Z2189,Z2189⟩,Z2984⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z3104 u92 92) u108 108) u116 116) u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,Z3878,Z1203,Z1203⟩,⟨Z1829,(R (R Z5720 u96 96) u112 112),Z1829,Z1829⟩,⟨(R u45 Z2330 45),(R Z6839 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3337,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1414,(R (R (R Z5143 u78 78) u96 96) u112 112),Z1414,Z1414⟩,⟨Z1925,(R Z5809 u112 112),Z1925,Z1925⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7742 u104 104) u116 116),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u76 Z501 76),Z3527,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1567 29),(R (R Z5459 u96 96) u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2116 109),(R (R Z6004 u68 68) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u120 (R u118 Z2776 118) 120)⟩,⟨⟨(R Z747 u16 16),Z3710,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1765,(R Z5602 u96 96),Z1765,Z1765⟩,⟨Z2241,(R Z6546 u116 116),Z2241,Z2241⟩,(R Z2994 u114 114)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z3183 u54 54) u61 61),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u93 Z1293 93),Z3882,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1833,(R Z5735 u96 96),Z1833,Z1833⟩,⟨(R u45 Z2336 45),(R (R Z6848 u68 68) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u72 Z276 72),Z3355,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1499 93),(R (R Z5185 u78 78) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z1972 u104 104),(R Z5866 u112 112),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R Z7776 u108 108) u116 116),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩⟩,⟨⟨(R u76 Z541 76),Z3585,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1627 u16 16),(R Z5494 u112 112),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2136,Z6068,Z2136,Z2136⟩,Z2946⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u114 114),Z3763,(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,⟨(R u103 Z1796 103),(R Z5644 u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2253,(R Z6572 u104 104),Z2253,Z2253⟩,(R u63 Z3018 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 (R u63 Z3267 63) 64),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z1353 82),(R Z4572 u112 112),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z1837,(R (R Z5744 u96 96) u112 112),Z1837,Z1837⟩,⟨(R u109 Z2361 109),(R (R (R Z6857 u68 68) u104 104) u116 116),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3452,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1506 29),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u103 Z2021 103),(R (R Z5984 u68 68) u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u49 Z2578 49)⟩,⟨⟨(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),Z3613,(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5527 u87 87) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2162,Z6194,Z2162,Z2162⟩,Z2975⟩,⟨⟨(R u93 Z1076 93),Z3823,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,(R Z5675 u112 112),Z1821,Z1821⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6606 u104 104) u116 116),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R (R Z3051 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3100 u92 92) u116 116) u128 128),Z35,Z35⟩,⟨(R u82 Z1138 82),Z3868,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1826,(R Z5714 u96 96),Z1826,Z1826⟩,⟨(R u109 Z2322 109),(R (R Z6820 u68 68) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R u64 Z3276 64),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u83 Z1403 83),(R (R Z5133 u78 78) u112 112),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5797 u112 112),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u45 Z2386 45),(R Z7734 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z455,Z3460,Z455,Z455⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5438 u112 112),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2084 45),(R Z5996 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z2654 u20 20) u56 56)⟩,⟨⟨(R Z694 u16 16),Z3642,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1736,(R (R Z5572 u87 87) u112 112),Z1736,Z1736⟩,⟨(R Z2236 u108 108),Z6536,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2985⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 (R u93 Z3141 93) 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),Z3879,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1830,(R Z5722 u96 96),Z1830,Z1830⟩,⟨(R u45 Z2331 45),(R (R Z6840 u68 68) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z244,Z3351,Z244,Z244⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z5145 u78 78) u96 96),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z1937,(R Z5845 u112 112),Z1937,Z1937⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7748 u108 108) u116 116),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z510 u78 78),Z3531,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5461 u96 96),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2121 109),(R (R Z6006 u68 68) u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨⟨(R Z748 u16 16),Z3733,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1787 u39 39),(R (R Z5603 u96 96) u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2243,(R Z6548 u116 116),Z2243,Z2243⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3207 u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1310,Z3885,Z1310,Z1310⟩,⟨Z1834,(R (R Z5738 u96 96) u112 112),Z1834,Z1834⟩,⟨(R u45 Z2338 45),(R (R Z6849 u68 68) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u72 Z277 72),Z3357,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1501 29),(R (R Z5217 u79 79) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u119 (R u103 Z2015 103) 119),(R Z5954 u68 68),(R u119 (R u103 Z2015 103) 119),(R u119 (R u103 Z2015 103) 119)⟩,⟨(R u49 Z2524 49),(R (R (R Z7797 u104 104) u108 108) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u76 Z542 76),Z3589,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5500 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2150,(R Z6074 u108 108),Z2150,Z2150⟩,Z2962⟩,⟨⟨(R u84 (R u83 Z970 83) 84),Z3793,(R u84 (R u83 Z970 83) 84),(R u84 (R u83 Z970 83) 84)⟩,⟨(R u103 Z1809 103),(R Z5645 u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2254,(R Z6578 u116 116),Z2254,Z2254⟩,Z3028⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 (R u63 Z3268 63) 64),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1360,(R (R (R Z5068 u78 78) u79 79) u112 112),Z1360,Z1360⟩,⟨Z1838,(R (R Z5745 u96 96) u112 112),Z1838,Z1838⟩,⟨(R u109 Z2363 109),(R (R (R Z6863 u68 68) u108 108) u116 116),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z300,Z3454,Z300,Z300⟩,⟨(R u29 Z1507 29),(R (R Z5265 u79 79) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u119 (R u103 Z2022 103) 119),(R (R Z5988 u68 68) u92 92),(R u119 (R u103 Z2022 103) 119),(R u119 (R u103 Z2022 103) 119)⟩,(R u49 Z2589 49)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3615,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1712,(R (R Z5536 u87 87) u96 96),Z1712,Z1712⟩,⟨Z2182,(R (R Z6472 u88 88) u116 116),Z2182,Z2182⟩,Z2976⟩,⟨⟨(R Z1116 u18 18),Z3830,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1822,(R Z5700 u112 112),Z1822,Z1822⟩,⟨(R u109 Z2313 109),(R (R Z6630 u108 108) u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z3101 u92 92) u108 108) u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u118 (R u82 Z1140 82) 118),Z3873,(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,⟨Z1827,(R Z5718 u96 96),Z1827,Z1827⟩,⟨(R u109 Z2326 109),(R (R (R Z6822 u68 68) u88 88) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R u64 Z3280 64),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u83 Z1404 83),(R (R Z5141 u78 78) u96 96),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5802 u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7735 u116 116),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z478,Z3463,Z478,Z478⟩,⟨(R u29 Z1565 29),(R Z5449 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2110 109),(R (R Z5998 u68 68) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u120 (R u118 Z2774 118) 120)⟩,⟨⟨(R Z695 u16 16),Z3651,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1761 u114 114),(R (R Z5578 u87 87) u112 112),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2237 u108 108),(R Z6542 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z2991⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R u109 (R u93 Z3150 93) 109),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u93 Z1287 93),Z3880,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1831,(R Z5732 u96 96),Z1831,Z1831⟩,⟨(R u45 Z2333 45),(R (R Z6841 u68 68) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z247,Z3352,Z247,Z247⟩,⟨(R u29 Z1477 29),(R (R Z5160 u78 78) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z1968,(R Z5855 u112 112),Z1968,Z1968⟩,⟨(R Z2457 u16 16),(R (R Z7769 u104 104) u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z512,Z3566,Z512,Z512⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5476 u112 112),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2122 109),(R (R Z6008 u68 68) u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u84 (R u82 Z920 82) 84),Z3756,(R u84 (R u82 Z920 82) 84),(R u84 (R u82 Z920 82) 84)⟩,⟨(R Z1788 u39 39),(R Z5605 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2247,Z6558,Z2247,Z2247⟩,(R u63 Z3005 63)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R u63 (R (R Z3237 u55 55) u61 61) 63),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1328 u18 18),Z3886,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z1835,(R Z5740 u96 96),Z1835,Z1835⟩,⟨(R u45 Z2339 45),(R (R Z6850 u68 68) u116 116),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u72 Z285 72),Z3359,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1502 29),(R (R (R Z5230 u79 79) u87 87) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u103 Z2016 103),(R Z5958 u68 68),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u76 Z547 76),Z3591,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5501 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2151,(R Z6078 u116 116),Z2151,Z2151⟩,Z2965⟩,⟨⟨(R (R (R u83 (R Z988 u81 81) 83) u87 87) u115 115),Z3794,(R (R (R u83 (R Z988 u81 81) 83) u87 87) u115 115),(R (R (R u83 (R Z988 u81 81) 83) u87 87) u115 115)⟩,⟨Z1818,(R Z5657 u96 96),Z1818,Z1818⟩,⟨Z2256,(R Z6580 u116 116),Z2256,Z2256⟩,Z3029⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R u64 (R u63 Z3270 63) 64),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1383,(R (R Z5097 u78 78) u112 112),Z1383,Z1383⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z5750 u96 96),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z7653 u88 88) u108 108),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3455,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1508 29),(R (R Z5280 u79 79) u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5990 u68 68),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3620,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1723,(R (R (R Z5537 u87 87) u96 96) u112 112),Z1723,Z1723⟩,⟨(R Z2183 u108 108),(R Z6494 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2978⟩,⟨⟨(R Z1119 u54 54),Z3854,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1823,(R Z5710 u96 96),Z1823,Z1823⟩,⟨(R u109 Z2315 109),(R (R Z6632 u108 108) u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3056⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9198 ok9198)
