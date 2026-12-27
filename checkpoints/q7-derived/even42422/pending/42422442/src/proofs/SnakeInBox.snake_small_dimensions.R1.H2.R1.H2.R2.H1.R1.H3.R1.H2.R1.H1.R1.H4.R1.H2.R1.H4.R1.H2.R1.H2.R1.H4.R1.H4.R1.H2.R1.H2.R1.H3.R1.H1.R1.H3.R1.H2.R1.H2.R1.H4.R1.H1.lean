import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s31644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 1071961176664227982) (lf 138550008840236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854107422429315212) (lf 1130534357481406472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803301) (lf 135249460641806) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 109960357789828) (lf 3162479) (lf 109960357789828) (lf 109960357789828)) (node (lf 135801968320663) (lf 123159664394326) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269854691524) (lf 16845684774) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 69826438291535) (lf 118758262374436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5972877333) (lf 14362632278) (lf 5972877333) (lf 5972877333)) (node (lf 17114325175) (lf 9150593959243499175976) (lf 17114325175) (lf 17114325175)) (node (lf 1827037) (lf 7305541231908302716936) (lf 1827037) (lf 1827037)) (node (lf 16980549861) (lf 8781587036667273412678) (lf 16980549861) (lf 16980549861))) (node (node (lf 7046766631) (lf 1080969474624847936) (lf 7046766631) (lf 7046766631)) (node (lf 57729259970569) (lf 9371810780636921724982) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 134149546344456) (lf 1925283) (lf 1925283)) (lf 1040507))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 109963242962996) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1130533258238197772) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976939) (lf 9076843000750429503508) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167751181) (lf 3506553) (lf 5167751181) (lf 5167751181)) (node (lf 136902151184553) (lf 7084324435803647606824) (lf 136902151184553) (lf 136902151184553)) (node (lf 119311441748167) (lf 1130533261996294212) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144045712696983726) (lf 8560262118987189125158) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1351843) (lf 16912449603) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 8265006130714777223212) (lf 1663171) (lf 1663171)) (node (lf 15101305037) (lf 7674521149379438624776) (lf 15101305037) (lf 15101305037)) (node (lf 113038991888536552793096246) (lf 8707908152260916215888) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1044936279962468516) (lf 112155421147203) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502125705) (lf 9150548936441364922432) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 8707601870102859120652) (lf 16443580645) (lf 16443580645)) (lf 14093884496544902529086))) (node (node (node (lf 11074117765) (lf 3211601) (lf 11074117765) (lf 11074117765)) (node (lf 99517816152213) (lf 136351656640566) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461298487368) (lf 1130537656418992142) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 68726792429645) (lf 7674728322658879438870) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 122893) (lf 3539327) (lf 122893) (lf 122893)) (node (lf 2056381) (lf 9297969753449839362088) (lf 2056381) (lf 2056381)) (node (lf 9076798001593970114710) (lf 1130522267685158992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057856721) (lf 1062963873617641552) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 125906229469349) (lf 918841537642201128) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 7084369475098456277038) (lf 1630279) (lf 1630279)) (node (lf 2089183) (lf 936849886690279432) (lf 2089183) (lf 2089183)) (node (lf 135805189939383) (lf 135255500439656) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7315234853) (lf 1117010368419266646) (lf 7315234853) (lf 7315234853)) (node (lf 8560262142083443769480) (lf 9372026963314640552008) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927751) (lf 9076680866765797359628) (lf 7449927751) (lf 7449927751)) (lf 3416479))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 65424633159703) (lf 136352864600136) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 16845553686) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590605) (lf 828753601907441700) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3556941829) (lf 12215148598) (lf 3556941829) (lf 3556941829)) (node (lf 12953559213) (lf 9371846801737359360040) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509769) (lf 1130537662458789992) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528306159669) (lf 7969930296323065118788) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 96218610196615) (lf 1080971124496269356) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 8855401021365870575662) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 108860778528776) (lf 843877) (lf 843877)) (lf 136905775554745)) (node (node (lf 1433647) (lf 123156577386536) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 9371954913417183887446) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 81373390077966) (lf 1908841) (lf 1908841)) (lf 3309861)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 7583686701) (lf 105564793733166) (lf 7583686701) (lf 7583686701)) (node (lf 61028331806735) (lf 16845438984) (lf 61028331806735) (lf 61028331806735)) (node (lf 136904835899561) (lf 7969732111551181389844) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 109962438189188) (lf 3482023) (lf 109962438189188) (lf 109962438189188)) (node (lf 9076626847213796245654) (lf 139652339056726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269451923604) (lf 138003206307928) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 140203907735787) (lf 134151425392676) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 153937533648904) (lf 15033720928) (lf 153937533648904) (lf 153937533648904)) (node (lf 1581121) (lf 9372026945722454507560) (lf 1581121) (lf 1581121)) (node (lf 1827027) (lf 76974940848136) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618513076) (lf 9076770970644182138950) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 57727112224777) (lf 963880282359513160) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 8855355989767643299894) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876069) (lf 6124958620587021942796) (lf 1876069) (lf 1876069)) (lf 2056427))) (node (node (node (lf 4630585349) (lf 3375433) (lf 4630585349) (lf 4630585349)) (node (lf 16308936883) (lf 123157382692916) (lf 16308936883) (lf 16308936883)) (node (lf 6510223439) (lf 9395462156) (lf 6510223439) (lf 6510223439)) (node (lf 16040943819) (lf 7305649325995941199894) (lf 16040943819) (lf 16040943819))) (node (node (lf 112159649513604) (lf 3375485) (lf 112159649513604) (lf 112159649513604)) (node (lf 1116998273120780456) (lf 8264916056523206393896) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 135804250415303) (lf 13153894427) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584211053) (lf 127554489745446) (lf 7584211053) (lf 7584211053))) (node (node (lf 1351717) (lf 17047249022) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 7527172396562072010796) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16980353229) (lf 828752500516749320) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672231) (lf 130855843250256) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1044936279962452104) (lf 1117004870861127756) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455598217) (lf 9372062987713613070400) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 7305658327697637818380) (lf 15906676933) (lf 15906676933)) (lf 140204310388927))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (node (lf 101716973625493) (lf 112163071557696) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 138001058529300) (lf 132506252353737) (lf 132506252353737)) (node (lf 110016382146554406048989228) (lf 108861718052886) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 106505) (lf 11274838056) (lf 106505) (lf 106505)) (node (lf 1466539) (lf 9371765736944066543656) (lf 1466539) (lf 1466539)) (node (lf 6510288983) (lf 1130537660848177232) (lf 6510288983) (lf 6510288983)) (node (lf 132507124990160) (lf 1108004267937939544) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 125906229436549) (lf 1080971124227833896) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768226848834) (lf 9371765740242601426990) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1585320401457348696) (lf 12349145096) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9150697582724241866934)) (node (node (lf 95119232770189) (lf 1144046255204073539) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 1008918473160114252) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 8707754992490189996044) (lf 6912794663) (lf 6912794663)) (lf 3522827))) (node (node (node (lf 11208351879) (lf 3195235) (lf 11208351879) (lf 11208351879)) (node (lf 11437512780695877238806) (lf 117661435084876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16443449555) (lf 1130533259848810532) (lf 16443449555) (lf 16443449555)) (node (lf 9298240007368016167116) (lf 1062950678135930916) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 8855355982071061905448) (lf 16980091053) (lf 16980091053)) (node (lf 16711950553) (lf 1130537662727225452) (lf 16711950553) (lf 16711950553)) (node (lf 13724936103172250681444) (lf 114362363281476) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 127005875364007) (lf 864786796906020910) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 9150666020136072118318) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 8781587002582412951560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 136905641238745)) (node (node (lf 61026049810471) (lf 139649252048936) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 1130481580922486792) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642313) (lf 8560036925811680657422) (lf 66528037642313) (lf 66528037642313)) (lf 3309863)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 368681) (lf 117659421818926) (lf 368681) (lf 368681)) (node (lf 100949364644900102929465358) (lf 1130493675819008012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789159081) (lf 12349243412) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624254603) (lf 3309941) (lf 13624254603) (lf 13624254603)) (node (lf 101717107974313) (lf 139653010145376) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106488855) (lf 138005085356148) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203907735727) (lf 7674728331454972461094) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237135) (lf 16107462768) (lf 1237135) (lf 1237135)) (node (lf 106115624304824) (lf 8264925065921484406828) (lf 106115624304824) (lf 106115624304824)) (node (lf 2056403) (lf 7674485120582419595272) (lf 2056403) (lf 2056403)) (node (lf 66528440377399) (lf 127556637229126) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 101716168335497) (lf 1080973869248479299) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614661) (lf 9371954895824997842998) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 7969633027961332547596) (lf 7047258149) (lf 7047258149)) (lf 114852565098911132447113276))) (node (node (node (lf 2483200005) (lf 3457357) (lf 2483200005) (lf 2483200005)) (node (lf 8929043885775664726162) (lf 139650057355316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 138001058480142) (lf 5436448841) (lf 5436448841)) (node (lf 1941613) (lf 8560036930209727168534) (lf 1941613) (lf 1941613))) (node (node (lf 112161729912964) (lf 3473789) (lf 112161729912964) (lf 112161729912964)) (node (lf 516147) (lf 6715398561528040243240) (lf 516147) (lf 516147)) (node (lf 118211661586583) (lf 1130522267014070342) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129722695761) (lf 1107993272821661764) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88255274414894044227608610) (lf 810740302842593320) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13758963909) (lf 8855401020266358947884) (lf 13758963909) (lf 13758963909)) (node (lf 6376054863) (lf 90169080578056) (lf 6376054863) (lf 6376054863)) (node (lf 136905775440055) (lf 127557845188696) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11611234443) (lf 117653516173379) (lf 11611234443) (lf 11611234443)) (node (lf 128107668971721) (lf 1080973869248528456) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369543845) (lf 936849886958714892) (lf 15369543845) (lf 15369543845)) (lf 1148555359906676926))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 134702859460757) (lf 136352327729216) (lf 134702859460757) (lf 134702859460757)) (node (lf 131956429430984) (lf 16845537300) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104127639725) (lf 9076770944255903072278) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225023080049508360) (lf 11543273516) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1548349) (lf 8855301938875533361192) (lf 1548349) (lf 1548349)) (node (lf 66526963769417) (lf 1130533263338471512) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577896691) (lf 15973417070) (lf 16577896691) (lf 16577896691))) (node (node (lf 8412526040113556504708) (lf 1144021519011135528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 7527172397661583638574) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025179345) (lf 8560172030501967134728) (lf 123710025179345) (lf 123710025179345)) (lf 66528440393833)) (node (node (lf 130304812884133) (lf 95668786282536) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 9150593979034708475980) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 8560262104693537964044) (lf 15638257831) (lf 15638257831)) (lf 3375385))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669491) (lf 138552156323916) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443482329) (lf 1130512369261789222) (lf 16443482329) (lf 16443482329)) (node (lf 9298226494919463764140) (lf 107763145932836) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12282159251) (lf 13423370312) (lf 12282159251) (lf 12282159251)) (node (lf 8523341879) (lf 963862685006020648) (lf 8523341879) (lf 8523341879)) (node (lf 778333) (lf 16846274670) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 9076843027138708570180) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8486285992611741450374) (lf 900827139535339566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745223) (lf 9298059832039456702516) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876163) (lf 8707836055084459556872) (lf 1876163) (lf 1876163)) (lf 1121531563521933528)) (node (node (lf 131403384971407) (lf 105564659515436) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629957) (lf 1130494775062216712) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807751456828358694338600) (lf 12349194254) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506477)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 532521) (lf 138550143057966) (lf 532521) (lf 532521)) (node (lf 44535523156041) (lf 1130512367516958732) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855486620552901755048) (lf 114359142055956) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 909820592747806859) (lf 3375481) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 136901614297257) (lf 138555109113976) (lf 136901614297257) (lf 136901614297257)) (node (lf 103367511432038939215151174) (lf 1130517868833275972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372026984762366017710) (lf 7969885243834116915238) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1843393) (lf 16643981379) (lf 1843393) (lf 1843393)) (node (lf 614467) (lf 7896026213243641315372) (lf 614467) (lf 614467)) (node (lf 6510321741) (lf 78074452492296) (lf 6510321741) (lf 6510321741)) (node (lf 69826975260759) (lf 135253218738246) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 128105521160357) (lf 1135017070347386952) (lf 128105521160357) (lf 128105521160357)) (node (lf 119311039013063) (lf 9298059838636526469184) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852564549) (lf 82472767504396) (lf 7852564549) (lf 7852564549)) (lf 1139548160517701820))) (node (node (node (lf 10000343173) (lf 3408207) (lf 10000343173) (lf 10000343173)) (node (lf 11363716799950764785684) (lf 12214452278) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 62128917192777) (lf 1130522263255973902) (lf 62128917192777) (lf 62128917192777)) (node (lf 59930564993069) (lf 972878684648833046) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11745222795) (lf 3408255) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558540946620442) (lf 8855220874082240544808) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8191327264458147414166) (lf 1130537660177088582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13577312605488510992464) (lf 1107994372333289542) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99517413531813) (lf 878307491728326696) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907571875973) (lf 9150666019036560490540) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114603743) (lf 8560036922513145774088) (lf 17114603743) (lf 17114603743)) (node (lf 135805995245751) (lf 134154915053656) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8633859947400709554314) (lf 139646433083459) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443769540) (lf 9150548940839411433544) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986815079) (lf 7305793435686459179020) (lf 7986815079) (lf 7986815079)) (lf 3219847))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (node (lf 9002839869819446395028) (lf 13422411848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839151123) (lf 1130533258909286422) (lf 5839151123) (lf 5839151123)) (node (lf 132507057823917) (lf 129752439291926) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 13087653934) (lf 12013723795) (lf 12013723795)) (node (lf 4094074925) (lf 8265042157312772997160) (lf 4094074925) (lf 4094074925)) (node (lf 12691900407449987498056) (lf 14496235547) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577880243) (lf 7969885260326791331908) (lf 16577880243) (lf 16577880243))) (node (node (lf 88859811084653856798556166) (lf 900827139401121836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963880284776317062) (lf 9371846805035894243374) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101305049) (lf 7969885227341442498568) (lf 15101305049) (lf 15101305049)) (lf 1693419988264583256)) (node (node (lf 1062944631225090188) (lf 109962437656616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 1135039055815114830) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 127552744914956) (lf 16577781959) (lf 16577781959)) (lf 3178789))) (node (node (node (lf 598025) (lf 3178861) (lf 598025) (lf 598025)) (node (lf 135802102669479) (lf 16107044942) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443449493) (lf 1130533259983028262) (lf 16443449493) (lf 16443449493)) (node (lf 69826572574767) (lf 8560262117887677497380) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429642887) (lf 1335374) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 8855401018067335692328) (lf 1581247) (lf 1581247)) (node (lf 761883) (lf 5239505895649074839560) (lf 761883) (lf 761883)) (node (lf 139104933028021) (lf 134153572876356) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 2751782949) (lf 963877534721294388) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874309) (lf 9298276004821570879540) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 9076842994153359736840) (lf 1892547) (lf 1892547)) (lf 1121531562716496056)) (node (node (lf 855780147877691534) (lf 117659287601196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898132676) (lf 1130517864806744072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404873) (lf 9076770939857856561166) (lf 132506789404873) (lf 132506789404873)) (lf 3359031))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 286725) (lf 286725)) (node (lf 8781505959233624260750) (lf 139649520484396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 1130537656016338952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789388489) (lf 7674521155976508391444) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 900812293645844612) (lf 3285391) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7010591510958326464662) (lf 131955757547606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990910679371776148) (lf 138001864130628) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 69826438094895) (lf 127554355527716) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5972877321) (lf 14362001475) (lf 5972877321) (lf 5972877321)) (node (lf 1564847) (lf 9298167911833444024360) (lf 1564847) (lf 1564847)) (node (lf 1810643) (lf 7674476113383164837896) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 9076734941847163109446) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 57727112241161) (lf 918844288233209928) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 7896107283534492270646) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990851) (lf 135249057988616) (lf 1990851) (lf 1990851)) (lf 2072827))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434569) (lf 1130534357749841932) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040960235) (lf 127553281785876) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 3539321) (lf 112711552835723) (lf 112711552835723)) (node (lf 864792845495992488) (lf 7379472340983537303592) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441748119) (lf 1130534361507938372) (lf 119311441748119) (lf 119311441748119)) (node (lf 1974385) (lf 8707836071577133973542) (lf 1974385) (lf 1974385))) (node (node (lf 1368227) (lf 16913031292) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 8855301941074556616748) (lf 1728707) (lf 1728707)) (node (lf 16980386013) (lf 7969669054559328321544) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672243) (lf 9076843033735778336848) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1044928033423917192) (lf 112163272900684) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147913) (lf 9371909865326282195008) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 90169349013516) (lf 15638241477) (lf 15638241477)) (lf 14093884496544902398014))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 134702322573461) (lf 138550679928886) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 1130538755930636302) (lf 123709085556937) (lf 123709085556937)) (node (lf 59930162339885) (lf 8560172038198548529174) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 122889) (lf 131954482479139) (lf 122889) (lf 122889)) (node (lf 1564851) (lf 7084369471799921393704) (lf 1564851) (lf 1564851)) (node (lf 1777753) (lf 1130531063778312272) (lf 1777753) (lf 1777753)) (node (lf 1085498367919587536) (lf 1071971072872398928) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 99517413499013) (lf 963877533915988008) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 819750794927980590) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843297) (lf 972878683709308936) (lf 1843297) (lf 1843297)) (node (lf 9372063017957968363734) (lf 135255768875116) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 7315234829) (lf 1117024657037197347) (lf 7315234829) (lf 7315234829)) (node (lf 8560262142083443753096) (lf 9372062992111659581512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 107761535320076) (lf 7449927719) (lf 7449927719)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 11437260579116744491030) (lf 138551887888456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14430134419) (lf 1130511269615927332) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590573) (lf 7305658340891777351716) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147925139) (lf 12214362166) (lf 12147925139) (lf 12147925139)) (node (lf 16980123837) (lf 918826688195428392) (lf 16980123837) (lf 16980123837)) (node (lf 136904298930391) (lf 1130538761970434152) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329415221) (lf 8560226106682844512324) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 127005338443943) (lf 1116987276527599660) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453701) (lf 9150548926545760272430) (lf 44535120453701) (lf 44535120453701)) (node (lf 876647) (lf 7969930263337716285448) (lf 876647) (lf 876647)) (lf 136905775456473)) (node (node (lf 3154436111) (lf 131952670539816) (lf 3154436111) (lf 3154436111)) (node (lf 112713566560397) (lf 9372063005305799114848) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454227529) (lf 82472901722126) (lf 62129454227529) (lf 62129454227529)) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 385065) (lf 109962840309806) (lf 385065) (lf 385065)) (node (lf 61028197523471) (lf 1130481581190922252) (lf 61028197523471) (lf 61028197523471)) (node (lf 128108474212521) (lf 7305658332095684329492) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1006739467) (lf 3178869) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651826838) (lf 131956428636256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269854576788) (lf 138004280049768) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 132507192090799) (lf 1044936279760633894) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 153937533632520) (lf 15033172035) (lf 153937533632520) (lf 153937533632520)) (node (lf 175926223028284) (lf 9372062974519473537064) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827019) (lf 6051171642093026263048) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 118760544075846) (lf 2023543) (lf 2023543))) (node (node (lf 7046766601) (lf 963880277192015939) (lf 7046766601) (lf 7046766601)) (node (lf 99135164195684672269221896) (lf 8265105215404137693238) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 7231763265011608305676) (lf 7315726437) (lf 7315726437)) (lf 2072701))) (node (node (node (lf 1409392645) (lf 3457353) (lf 1409392645) (lf 1409392645)) (node (lf 12282388627) (lf 131953475846196) (lf 12282388627) (lf 12282388627)) (node (lf 7583965263) (lf 16845471756) (lf 7583965263) (lf 7583965263)) (node (lf 16040943787) (lf 90170020102166) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891447050372) (lf 3391869) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1116998273120764072) (lf 8855211866882985787432) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 119311441649815) (lf 16845930564) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856913489) (lf 891820490707484740) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29140078370853) (lf 774711505823563816) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338135) (lf 7305649318299359805448) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672215) (lf 134154378182736) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1400875) (lf 1135019269370642508) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 918844280381472840) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 7969741114352389636108) (lf 15906676901) (lf 15906676901)) (lf 1148555360443678942))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702591025317) (lf 12885540928) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 1130531059751780372) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104396091627) (lf 7969930271034297679894) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5435924489) (lf 13087604776) (lf 5435924489) (lf 5435924489)) (node (lf 2056371) (lf 7379562412976084877352) (lf 2056371) (lf 2056371)) (node (lf 66526426882121) (lf 1130538760359821392) (lf 66526426882121) (lf 66526426882121)) (node (lf 132507124957392) (lf 14497022040) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 8412526040113757855906) (lf 1116985077504344104) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217785703672605851654) (lf 7379562416274619760686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457348688) (lf 7305793433487435923464) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9372063017957162926262)) (node (node (lf 130303739125925) (lf 1144046259834699888) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 1080976068271784012) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 108861046964236) (lf 16040927463) (lf 16040927463)) (lf 3375377))) (node (node (node (lf 13355835527) (lf 3260771) (lf 13355835527) (lf 13355835527)) (node (lf 11437512784544503480342) (lf 123158993305676) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564352149) (lf 16845668388) (lf 14564352149) (lf 14564352149)) (node (lf 9298240007368016167084) (lf 12349374500) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838659603) (lf 13087801408) (lf 5838659603) (lf 5838659603)) (node (lf 4362592311) (lf 9150503887250951602216) (lf 4362592311) (lf 4362592311)) (node (lf 16711885001) (lf 16846258284) (lf 16711885001) (lf 16711885001)) (node (lf 13724918087124272316468) (lf 8560262135479863541828) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 127005338427527) (lf 878307492130979886) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852103) (lf 9298276001523035996206) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892581) (lf 9076734907762302648328) (lf 1892581) (lf 1892581)) (lf 136905641238713)) (node (node (lf 61026049777679) (lf 95669054717996) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960662733) (lf 1130484879457419272) (lf 130306960662733) (lf 130306960662733)) (node (lf 108807751488355205487820872) (lf 91268994875406) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 532525) (lf 123156980039726) (lf 532525) (lf 532525)) (node (lf 100949364644900102929432590) (lf 1130494775330652172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835670185) (lf 8560181044298291658772) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 136901614297269) (lf 136355548954736) (lf 136901614297269) (lf 136901614297269)) (node (lf 65426915254295) (lf 138005219573878) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203773485231) (lf 8560172046994641551398) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1564823) (lf 16107044931) (lf 1564823) (lf 1564823)) (node (lf 1597507) (lf 8855220876281263800364) (lf 1597507) (lf 1597507)) (node (lf 2056395) (lf 7969633025762309292040) (lf 2056395) (lf 2056395)) (node (lf 69827109511255) (lf 129755660517446) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 128105521160359) (lf 1080973874818842696) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125765) (lf 9372026953419035902006) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852630117) (lf 8707502790911056789516) (lf 7852630117) (lf 7852630117)) (lf 1139548161054703836))) (node (node (node (lf 4630683653) (lf 3490125) (lf 4630683653) (lf 4630683653)) (node (lf 1482805) (lf 105565330604086) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 1130511268139532302) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930667) (lf 91269531746326) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 516139) (lf 7084333443002902364200) (lf 516139) (lf 516139)) (node (lf 135804653068487) (lf 1130531063107223622) (lf 135804653068487) (lf 135804653068487)) (node (lf 7584194665) (lf 13154844740) (lf 7584194665) (lf 7584194665))) (node (node (lf 88255274378863047984037892) (lf 878300894658461736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 9150548925446248644652) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523604055) (lf 828753600028393480) (lf 8523604055) (lf 8523604055)) (node (lf 136905775308983) (lf 9003074076237361938520) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15772000427) (lf 131954482479182) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013001) (lf 1117002666804363336) (lf 119311039013001) (lf 119311039013001)) (node (lf 9003074085041038983332) (lf 1062950676525318156) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 9408965512754617893054))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 134702322458773) (lf 138551351017536) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080987069898653896) (lf 1130511268676403222) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 130307900154029) (lf 118757322850326) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 13087637548) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 7527172394363048755240) (lf 4362575925) (lf 4362575925)) (node (lf 6510288969) (lf 1130534362850115672) (lf 6510288969) (lf 6510288969)) (node (lf 16443662547) (lf 16376070260) (lf 16443662547) (lf 16443662547))) (node (node (lf 1368103) (lf 878297596391964716) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 900815588220796974) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101321433) (lf 9076680864566774104072) (lf 15101321433) (lf 15101321433)) (lf 66528440393817)) (node (node (lf 130303739076749) (lf 98967321215016) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 9298276018015710412876) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 8707836057283482812428) (lf 16577847527) (lf 16577847527)) (lf 3424537))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 105015777091751) (lf 139651667968076) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832836757) (lf 1130517866820010022) (lf 14832836757) (lf 14832836757)) (node (lf 9298240007367613317292) (lf 8560181053094384680996) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429642899) (lf 13691543628) (lf 14429642899) (lf 14429642899)) (node (lf 8523341871) (lf 1116985074618318888) (lf 8523341871) (lf 8523341871)) (node (lf 761939) (lf 1130538762775740532) (lf 761939) (lf 761939)) (node (lf 16443662517) (lf 127556503011396) (lf 16443662517) (lf 16443662517))) (node (node (lf 8486322021408760414342) (lf 1080959579020197934) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964745) (lf 1080962874132250676) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876131) (lf 9002983960264349253640) (lf 1876131) (lf 1876131)) (lf 1121531563521933496)) (node (node (lf 131404458746023) (lf 109962706092076) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 138001058430984) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751488355205487591464) (lf 107761669537806) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375413)))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 1335435) (lf 1335435)) (node (lf 7583834153) (lf 139649654702126) (lf 7583834153) (lf 7583834153)) (node (lf 53331750412365) (lf 1130517865075179532) (lf 53331750412365) (lf 53331750412365)) (node (lf 9150634525732254580904) (lf 8707836061681529323540) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 106115288703145) (lf 139654620758136) (lf 106115288703145) (lf 106115288703145)) (node (lf 103366625961301253300994070) (lf 972885277557686299) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1080995317913796782) (lf 108862791794726) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1835200) (lf 16644595832) (lf 1835200) (lf 1835200)) (node (lf 680003) (lf 9371765739143089799212) (lf 680003) (lf 680003)) (node (lf 8389402717) (lf 7674512142180183867400) (lf 8389402717) (lf 8389402717)) (node (lf 69826975260727) (lf 8560262142076933308496) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 128104447385737) (lf 1144024267454660680) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 918839882334961728) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 6125057699778824273932) (lf 7852564517) (lf 7852564517)) (lf 9335178535360133824700))) (node (node (node (lf 11074084997) (lf 3457359) (lf 11074084997) (lf 11074084997)) (node (lf 101716973740197) (lf 117659958689846) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 1130531059349127182) (lf 6510223433) (lf 6510223433)) (node (lf 68727060930637) (lf 1107986673470193686) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222791) (lf 3441023) (lf 11745222791) (lf 11745222791)) (node (lf 1564861) (lf 9150368779262130241576) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571222) (lf 1130538759688732742) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192107241) (lf 13289062470) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95119098552453) (lf 900812295390167080) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369609413) (lf 9298239971626505338924) (lf 15369609413) (lf 15369609413)) (node (lf 1843423) (lf 91268592222216) (lf 1843423) (lf 1843423)) (node (lf 140204310323415) (lf 135254426697816) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1417261) (lf 139651063988302) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 9371909869724328706120) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274567) (lf 7969876222341210996748) (lf 7047274567) (lf 7047274567)) (lf 3293443))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (node (lf 9002857884217955877012) (lf 117661166649416) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761491) (lf 1130534358420930582) (lf 1761491) (lf 1761491)) (node (lf 139104396091597) (lf 130851950936086) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 945853788350218387) (lf 12080930868) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8389107765) (lf 8855337967672552390696) (lf 8389107765) (lf 8389107765)) (node (lf 15101272279) (lf 16846094424) (lf 15101272279) (lf 15101272279)) (node (lf 16309182643) (lf 8560181070686570725444) (lf 16309182643) (lf 16309182643))) (node (node (lf 88859811120682653817520134) (lf 918841537910636588) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035937878814244998) (lf 8855355985369596788782) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15101305041) (lf 8560181037701221892104) (lf 15101305041) (lf 15101305041)) (lf 1693419988264484952)) (node (node (lf 1062952877763674252) (lf 112161460944936) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724082885) (lf 1144046255204073550) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 9003074034455920082956) (lf 16577781927) (lf 16577781927)) (lf 3195173))) (node (node (node (lf 4899282953) (lf 3195245) (lf 4899282953) (lf 4899282953)) (node (lf 135802102669463) (lf 16643981390) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443482309) (lf 1130534359494672422) (lf 16443482309) (lf 16443482309)) (node (lf 62129856700463) (lf 8707836070477622345764) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14429905047) (lf 639043) (lf 14429905047) (lf 14429905047)) (node (lf 17114341567) (lf 9150548923247225389096) (lf 17114341567) (lf 17114341567)) (node (lf 778267) (lf 5534653800828964536328) (lf 778267) (lf 778267)) (node (lf 16712114405) (lf 7969930297422576746566) (lf 16712114405) (lf 16712114405))) (node (node (lf 22542605918217) (lf 1116999922052169780) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 7527136373262611120182) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 127552476479496) (lf 1892515) (lf 1892515)) (lf 1121530463204868280)) (node (node (lf 1071961176664260774) (lf 123156845821996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8117504253868195217548) (lf 1130522262853320712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404841) (lf 118756785979406) (lf 132506789404841) (lf 132506789404841)) (lf 3424567))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362461229) (lf 98967723868206) (lf 4362461229) (lf 4362461229)) (node (lf 61028331806791) (lf 1130538755527983112) (lf 61028331806791) (lf 61028331806791)) (node (lf 132506789388457) (lf 8559964871516177481748) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 900812293645844612) (lf 3309935) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076653869361651925158) (lf 136353804124246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269854691476) (lf 138001998348358) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 110621361578709332567834670) (lf 9003074047650059616292) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5972860937) (lf 14362894422) (lf 5972860937) (lf 5972860937)) (node (lf 17114325167) (lf 9371954888128416448552) (lf 17114325167) (lf 17114325167)) (node (lf 1810635) (lf 7969624018563054534664) (lf 1810635) (lf 1810635)) (node (lf 16980549813) (lf 114362497499206) (lf 16980549813) (lf 16980549813))) (node (node (lf 2751766537) (lf 109956397858883) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852041) (lf 9298059833138968330294) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990819) (lf 5534662810227242549260) (lf 1990819) (lf 1990819)) (lf 2089211))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 12282405043) (lf 12080234548) (lf 12282405043) (lf 12282405043)) (node (lf 5436465225) (lf 1130537656284774412) (lf 5436465225) (lf 5436465225)) (node (lf 15906726091) (lf 9003074038853966594068) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 1116998273120780468) (lf 7527046293573482151976) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610110881991) (lf 1130537660042870852) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856946281) (lf 9076770953051996094502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1400995) (lf 17046986878) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 9150449846254446313516) (lf 1613893) (lf 1613893)) (node (lf 1810637) (lf 8707538817509052563464) (lf 1810637) (lf 1810637)) (node (lf 136905775538391) (lf 127557308317776) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8560118005452542083208) (lf 963882476215304259) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311039013061) (lf 9150666030031676768320) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241445) (lf 828753600296828940) (lf 15638241445) (lf 15638241445)) (lf 14093884496544365527102))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447589) (lf 139650191573046) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579145) (lf 16845488142) (lf 132505178579145) (lf 132505178579145)) (node (lf 68726792233005) (lf 107762206408726) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5435940873) (lf 11274616867) (lf 5435940873) (lf 5435940873)) (node (lf 1564843) (lf 7896026211044618059816) (lf 1564843) (lf 1564843)) (node (lf 53332287348809) (lf 1130533262801600592) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507124990184) (lf 1107999869891428432) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 125906229502117) (lf 1008898686447255592) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 7896026214343152943150) (lf 56630687948871) (lf 56630687948871)) (node (lf 12986944728738600517712) (lf 1044936277747367944) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9372063017957968363702)) (node (node (lf 59926403915789) (lf 1117024662070427760) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 9372081006510169096264) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 7969885229540465754124) (lf 7986798663) (lf 7986798663)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 11437512784544503578662) (lf 139651399532616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16309182611) (lf 1130512369127571492) (lf 16309182611) (lf 16309182611)) (node (lf 130307497500845) (lf 7969741127546529169444) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12147925125) (lf 13087719478) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 7896125290236420390952) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043081) (lf 16846225512) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727597867061) (lf 8707800059272789360708) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100616656707719) (lf 1135001675037114412) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933166964805) (lf 9150593962542034059310) (lf 48933166964805) (lf 48933166964805)) (node (lf 942183) (lf 8560226073697495678984) (lf 942183) (lf 942183)) (lf 136905775456441)) (node (node (lf 7449468967) (lf 136350717116456) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871693) (lf 2056219) (lf 130305886871693) (lf 130305886871693)) (node (lf 66527500738633) (lf 6125057700878335901710) (lf 66527500738633) (lf 66527500738633)) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 532527) (lf 112161863598126) (lf 532527) (lf 532527)) (node (lf 100949364644900102929465414) (lf 1130484879725854732) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803273) (lf 8560036929110215540756) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 80396297311661228071944203) (lf 3195253) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9076653868811560468630) (lf 136354475212896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 138004548485228) (lf 1761367) (lf 1761367)) (node (lf 140203907735783) (lf 12349390886) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 221203) (lf 15033983072) (lf 221203) (lf 221203)) (node (lf 12953575609) (lf 7084333445201925619756) (lf 12953575609) (lf 12953575609)) (node (lf 2056415) (lf 6124958618387998687240) (lf 2056415) (lf 2056415)) (node (lf 69827109511283) (lf 9003056051943247773766) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 101716168335525) (lf 963880284506996808) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877768) (lf 9150548930943806783542) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 7305550241306580729868) (lf 7852597349) (lf 7852597349)) (lf 14020088513050675216444))) (node (node (node (lf 2483134469) (lf 3375437) (lf 2483134469) (lf 2483134469)) (node (lf 16308953267) (lf 136351522422836) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 1130485979371716622) (lf 53331750395977) (lf 53331750395977)) (node (lf 15772246187) (lf 7231871356900223533078) (lf 15772246187) (lf 15772246187))) (node (node (lf 112161729912970) (lf 3416479) (lf 112161729912970) (lf 112161729912970)) (node (lf 516157) (lf 9150359772062875484200) (lf 516157) (lf 516157)) (node (lf 135804250415255) (lf 1130517868967493702) (lf 135804250415255) (lf 135804250415255)) (node (lf 7584211049) (lf 936856486981271620) (lf 7584211049) (lf 7584211049))) (node (node (lf 29140078338053) (lf 878296496611885096) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953940559313576148996) (lf 1080958476085739564) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6510338127) (lf 7969732104954111623176) (lf 6510338127) (lf 6510338127)) (node (lf 140204444672183) (lf 135253889826896) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3154485291) (lf 1144026463994478659) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 8855355999663247949896) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 8707610877302113878028) (lf 16443547845) (lf 16443547845)) (lf 1148555360443678910))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (node (lf 134702591025301) (lf 117660629778496) (lf 134702591025301) (lf 134702591025301)) (node (lf 131955422757064) (lf 1130533258775068692) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057873101) (lf 8781587010278994346006) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 663565) (lf 11543085091) (lf 663565) (lf 663565)) (node (lf 2056363) (lf 7527136365566029725736) (lf 2056363) (lf 2056363)) (node (lf 5973401673) (lf 16846028880) (lf 5973401673) (lf 5973401673)) (node (lf 132506990739664) (lf 15570763880) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 8412490009117514285188) (lf 1134999476013858856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 8855301942174068244526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457315920) (lf 7674728314962298044424) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9372058511608756486326)) (node (node (lf 130303739125901) (lf 1144052856904466556) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053954476615417994) (lf 8855401037858544992332) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577798375) (lf 8707800028486463782924) (lf 16577798375) (lf 16577798375)) (lf 3457297))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730988573316399126) (lf 131955086458956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443400389) (lf 138001058676774) (lf 16443400389) (lf 16443400389)) (node (lf 8855504637150434525356) (lf 7305793448880598712356) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3691175943) (lf 13423108168) (lf 3691175943) (lf 3691175943)) (node (lf 8523358271) (lf 9298077839840896450600) (lf 8523358271) (lf 8523358271)) (node (lf 136904298930377) (lf 1130537662861443182) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114419) (lf 9076770969544670511172) (lf 16712114419) (lf 16712114419))) (node (node (lf 6715398561535624495238) (lf 900815593925050414) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874311) (lf 9297978767246163886132) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925349) (lf 114358336749576) (lf 1925349) (lf 1925349)) (lf 136905641107641)) (node (node (lf 96218744414351) (lf 98967589650476) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301325) (lf 1130485978969063432) (lf 121510062301325) (lf 121510062301325)) (node (lf 108807751488355205487820840) (lf 936849887092932622) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375405)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 7583834157) (lf 131953073193006) (lf 7583834157) (lf 7583834157)) (node (lf 100949364644899552838074382) (lf 138001058463756) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052579048063176) (lf 108861583835156) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624270987) (lf 3277175) (lf 13624270987) (lf 13624270987)) (node (lf 106115288719529) (lf 138554572243056) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426781003847) (lf 2056376) (lf 65426781003847) (lf 65426781003847)) (node (lf 140203773452463) (lf 107763280150566) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1826959) (lf 16107724912) (lf 1826959) (lf 1826959)) (node (lf 565315) (lf 7084360466799689891884) (lf 565315) (lf 565315)) (node (lf 1126021967398977738) (lf 8559928836122088685576) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69827109511223) (lf 130855172161606) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 128104447402121) (lf 1117002669690388552) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 7527172407557188288576) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 78074720927756) (lf 7315693637) (lf 7315693637)) (lf 1139548161054703804))) (node (node (node (lf 4630814725) (lf 3539277) (lf 4630814725) (lf 4630814725)) (node (lf 64324987297813) (lf 109963377180726) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223437) (lf 1130512367651176462) (lf 6510223437) (lf 6510223437)) (node (lf 68726792478797) (lf 891813891356016662) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5301723147) (lf 3359103) (lf 5301723147) (lf 5301723147)) (node (lf 516123) (lf 7379481348182792060968) (lf 516123) (lf 516123)) (node (lf 135804116066455) (lf 1130533262130511942) (lf 135804116066455) (lf 135804116066455)) (node (lf 7584194641) (lf 936857586492899398) (lf 7584194641) (lf 7584194641))) (node (node (lf 88255274414891845003001860) (lf 819747502097350696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 9371909854331165917228) (lf 15369576645) (lf 15369576645)) (node (lf 8523604047) (lf 7674593206973476683784) (lf 8523604047) (lf 8523604047)) (node (lf 140204310421719) (lf 129756868477016) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11745452171) (lf 136352529055822) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 8265105225299742343240) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 1107986672799105036) (lf 1892455) (lf 1892455)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 3440987) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424759972) (lf 139650862661696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 1130512368188047382) (lf 1728595) (lf 1728595)) (node (lf 139104396091621) (lf 127553416003606) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013707411) (lf 11678277678) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 900812289685913640) (lf 4362575917) (lf 4362575917)) (node (lf 8120967257) (lf 1130537661385048152) (lf 8120967257) (lf 8120967257)) (node (lf 16443662515) (lf 16510287990) (lf 16443662515) (lf 16443662515))) (node (node (lf 88858040197222780681601030) (lf 810742501865848876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044231) (lf 8855337970971087274030) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101321425) (lf 107761266884616) (lf 15101321425) (lf 15101321425)) (lf 66528440295513)) (node (node (lf 846771849111306380) (lf 100066832859176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 1117010363385823310) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 9076770938758344933388) (lf 16040911047) (lf 16040911047)) (lf 3490073))) (node (node (node (lf 73733) (lf 3228009) (lf 73733) (lf 73733)) (node (lf 135802505339063) (lf 14362001486) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443449541) (lf 1130522264866586662) (lf 16443449541) (lf 16443449541)) (node (lf 1957999) (lf 108862657576996) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 13690830915) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 1144006672785195048) (lf 12953575607) (lf 12953575607)) (node (lf 761931) (lf 16846323828) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 129755526299716) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8486322024707295297670) (lf 1116999921649516590) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 1116991671688085556) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 9076770936559321677832) (lf 1925351) (lf 1925351)) (lf 1121531563521802424)) (node (node (lf 131403384938639) (lf 112161729380396) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 1130511267736879112) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205353373736) (lf 108861181181966) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391797)))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 925737) (lf 100067638165556) (lf 925737) (lf 925737)) (node (lf 62127843434573) (lf 1130522263121756172) (lf 62127843434573) (lf 62127843434573)) (node (lf 9150666052579047833768) (lf 9076770943156391444500) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3020005387) (lf 3424633) (lf 3020005387) (lf 3020005387)) (node (lf 136902151184565) (lf 139654889193596) (lf 136902151184565) (lf 136902151184565)) (node (lf 103367511432038939215151126) (lf 1130522266879852612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144046262788374702) (lf 8560226090190170095654) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 303139) (lf 16912449571) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 7379562415175108132908) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 81372987424776) (lf 8389369933) (lf 8389369933)) (node (lf 69826975162423) (lf 9076770976141740277840) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 128105521160329) (lf 1144024264971190339) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614601) (lf 7896125303430559924288) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 828752500785184780) (lf 6778560549) (lf 6778560549)) (lf 2089087))) (node (node (node (lf 13221568645) (lf 3490127) (lf 13221568645) (lf 13221568645)) (node (lf 101716973740181) (lf 123157516910646) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965257) (lf 1130533258372415502) (lf 7583965257) (lf 7583965257)) (node (lf 68727060930605) (lf 12349259798) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95667109314694) (lf 3473791) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548467) (lf 9371729708147047514152) (lf 1548467) (lf 1548467)) (node (lf 9076770979996205891734) (lf 13288128539) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192107217) (lf 972891881070067792) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 125905692598437) (lf 900827139132686376) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758931077) (lf 9372062976718496792620) (lf 13758931077) (lf 13758931077)) (node (lf 17114587351) (lf 882806691161735176) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323383) (lf 129757942218856) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3020251173) (lf 1080981565829988419) (lf 3020251173) (lf 3020251173)) (node (lf 8560226109437932765320) (lf 9150593976835685220424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 8560172032700990390284) (lf 7047274535) (lf 7047274535)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424645268) (lf 123158724870216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1990867) (lf 1130537656955863062) (lf 1990867) (lf 1990867)) (node (lf 139104396091565) (lf 134150485868566) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1220629) (lf 12080144436) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 9150485872852442087464) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 1130533264412213352) (lf 14564384969) (lf 14564384969)) (node (lf 9224480056519836713138) (lf 9076689904751377694788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811120685952352403462) (lf 107213927071788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 1080959575597367342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101272273) (lf 8707754990291166740488) (lf 15101272273) (lf 15101272273)) (lf 1693419988130267224)) (node (node (lf 8707709974640019669132) (lf 11274928168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323595) (lf 1135043453861691470) (lf 130306155323595) (lf 130306155323595)) (node (lf 15503777959) (lf 129751768203276) (lf 15503777959) (lf 15503777959)) (lf 3227941))) (node (node (node (lf 110512261111941) (lf 3244397) (lf 110512261111941) (lf 110512261111941)) (node (lf 100617327796375) (lf 16912449614) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832672917) (lf 1130537658029604902) (lf 14832672917) (lf 14832672917)) (node (lf 69826438324303) (lf 9002983975657512042532) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 963870385950048390) (lf 1597518) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 9371909852132142661672) (lf 12819292335) (lf 12819292335)) (node (lf 680011) (lf 828739306377019400) (lf 680011) (lf 680011)) (node (lf 136905641205941) (lf 8560226107782356140102) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 57727112241189) (lf 1144021519816441908) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 7896071254737473241142) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 129751499767816) (lf 1990891) (lf 1990891)) (lf 2056315)) (node (node (lf 1071952929991475342) (lf 131952938975276) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707800064226900869260) (lf 1130531058946473992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835915977) (lf 127552879132686) (lf 136904835915977) (lf 136904835915977)) (lf 3473719))))) (node (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 385069) (lf 100067235512366) (lf 385069) (lf 385069)) (node (lf 44535523106831) (lf 9127026696) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835899593) (lf 82473304375316) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 109962438189190) (lf 3457393) (lf 109962438189190) (lf 109962438189190)) (node (lf 9076653869361651925142) (lf 138552827412566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098997070428668052) (lf 138002669437008) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 110620845065368920025317422) (lf 130852890460196) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 153937533648916) (lf 15033172003) (lf 153937533648916) (lf 153937533648916)) (node (lf 2089151) (lf 9150666016837537234984) (lf 2089151) (lf 2089151)) (node (lf 2056413) (lf 9076428662987640897544) (lf 2056413) (lf 2056413)) (node (lf 16443547829) (lf 8560262136579375169606) (lf 16443547829) (lf 16443547829))) (node (node (lf 7046766629) (lf 109964249645128) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874249) (lf 9371846809433940754486) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 6051171644292049518604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2056435))) (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 117659824472116) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192783) (lf 1130538755796418572) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726059) (lf 6125057705276382412822) (lf 15906726059) (lf 15906726059))) (node (node (lf 94567463469188) (lf 3219847) (lf 94567463469188) (lf 94567463469188)) (node (lf 1116994424628740264) (lf 7895981175048344272936) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 122610110881943) (lf 1130538759554515012) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856946257) (lf 118758396592166) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1466531) (lf 17046683715) (lf 1466531) (lf 1466531)) (node (lf 11953940561512800755778) (lf 9298023798844391161900) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 2072797) (lf 82472499068936) (lf 2072797) (lf 2072797)) (node (lf 136905775538359) (lf 129756331606096) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1044936279962468488) (lf 1080976073842098252) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035269) (lf 9298239982621621616704) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 7231871351402665394188) (lf 16443613413) (lf 16443613413)) (lf 115457101795695841518534718))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447573) (lf 109964048269376) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 1130493676355878932) (lf 132506252353741) (lf 132506252353741)) (node (lf 110016824881924623630630988) (lf 7674737329858134196246) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 663567) (lf 11275624488) (lf 663567) (lf 663567)) (node (lf 2056383) (lf 9150404808059149271080) (lf 2056383) (lf 2056383)) (node (lf 66526963769431) (lf 1130534362313244752) (lf 66526963769431) (lf 66526963769431)) (node (lf 1085498367919587536) (lf 13960151120) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 125905692565637) (lf 1080956277062172707) (lf 125905692565637) (lf 125905692565637)) (node (lf 47834057990151) (lf 8264961095818015064110) (lf 47834057990151) (lf 47834057990151)) (node (lf 12986944728738600517712) (lf 1107986672530669576) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9372063017957968232630)) (node (node (lf 90673421238057828838834188) (lf 1135039060579942512) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 963882476215320652) (lf 5302231115) (lf 5302231115)) (node (lf 7986798631) (lf 8560181039900245147660) (lf 7986798631) (lf 7986798631)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3162467) (lf 10134610055) (lf 10134610055)) (node (lf 11437512784544503578646) (lf 13690847308) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564352197) (lf 1130531060825522212) (lf 14564352197) (lf 14564352197)) (node (lf 139104127393965) (lf 91270471270436) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 98966046916740) (lf 12886237248) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980091061) (lf 8265060171711282511912) (lf 16980091061) (lf 16980091061)) (node (lf 15101272265) (lf 1130534364192292972) (lf 15101272265) (lf 15101272265)) (node (lf 66528306044981) (lf 8781587035567761784900) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 100617059360903) (lf 1135014320024813612) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 9371954891426951331886) (lf 57729259987013) (lf 57729259987013)) (node (lf 942187) (lf 8707800026287440527368) (lf 942187) (lf 942187)) (lf 136905775325369)) (node (node (lf 7449468943) (lf 138549740404776) (lf 7449468943) (lf 7449468943)) (node (lf 130306155323589) (lf 1130480481410842632) (lf 130306155323589) (lf 130306155323589)) (node (lf 57731139051561) (lf 90169483231246) (lf 57731139051561) (lf 57731139051561)) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 925743) (lf 11677581358) (lf 925743) (lf 925743)) (node (lf 100948774286038799349235726) (lf 1130485979237498892) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905372803241) (lf 936849887495585812) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 106115288719541) (lf 138553498501216) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426915254343) (lf 138004682702958) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192058031) (lf 7305793449980110340134) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 221195) (lf 16107044899) (lf 221195) (lf 221195)) (node (lf 12953559225) (lf 7895990184446622285868) (lf 12953559225) (lf 12953559225)) (node (lf 1728715) (lf 828740405888663560) (lf 1728715) (lf 1728715)) (node (lf 66528440377431) (lf 9076843028238220197958) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 92919941079177) (lf 1080973869248479267) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 9150593966940080570422) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 7674485122781442850828) (lf 7047258181) (lf 7047258181)) (lf 14020088513050138345532))) (node (node (node (lf 4630618117) (lf 3391821) (lf 4630618117) (lf 4630618117)) (node (lf 16308920467) (lf 138550545711156) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418185) (lf 1130494775464869902) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224444023324234301610) (lf 7305658333195195957270) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 3441021) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 499763) (lf 9371720700947792756776) (lf 499763) (lf 499763)) (node (lf 135804116164807) (lf 972886377069330459) (lf 135804116164807) (lf 135804116164807)) (node (lf 7584211025) (lf 1044942878038360132) (lf 7584211025) (lf 7584211025))) (node (node (lf 88253503491431971867082756) (lf 878297596123529256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940561512599404548) (lf 1116987273641574444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8523620447) (lf 8707601867903835865096) (lf 8523620447) (lf 8523620447)) (node (lf 136905775440087) (lf 9076843038133824847960) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11745468587) (lf 1144026468625399884) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 963880277192065096) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 91268860657676) (lf 16443547813) (lf 16443547813)) (lf 1148555360443547838))) (node (node (node (lf 1006706695) (lf 3211609) (lf 1006706695) (lf 1006706695)) (node (lf 103915996881045) (lf 131954281152576) (lf 103915996881045) (lf 103915996881045)) (node (lf 131956429430988) (lf 1130534358286712852) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057873069) (lf 114359276273686) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 663561) (lf 11544059948) (lf 663561) (lf 663561)) (node (lf 1126004373065187498) (lf 8265006128515753967656) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8120901719) (lf 1130531064315183192) (lf 8120901719) (lf 8120901719)) (node (lf 7986913395) (lf 15839199340) (lf 7986913395) (lf 7986913395))) (node (node (lf 8412526037914533249156) (lf 1144006675268616232) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768159698950) (lf 9150449847353957941294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401323098192) (lf 7969876220142187741192) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 2039929)) (node (node (lf 103915460010125) (lf 94569274638376) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 9150548943038434689100) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 114358605185036) (lf 15638257863) (lf 15638257863)) (lf 3522833))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957927) (lf 136353133035596) (lf 101717107957927) (lf 101717107957927)) (node (lf 14161584277) (lf 1130511269750145062) (lf 14161584277) (lf 14161584277)) (node (lf 9298240007368015970476) (lf 8560172045895129923620) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5838921751) (lf 13422362691) (lf 5838921751) (lf 5838921751)) (node (lf 4228309039) (lf 9371864816135868874792) (lf 4228309039) (lf 4228309039)) (node (lf 1117015867454570696) (lf 1130538762373087342) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980549875) (lf 118760409858116) (lf 16980549875) (lf 16980549875))) (node (node (lf 8486322024707362447522) (lf 900815587818102830) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453641) (lf 7379562419573154644020) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990885) (lf 8560262102494514708488) (lf 1990885) (lf 1990885)) (lf 136904835801273)) (node (node (lf 131403384971431) (lf 100067101294636) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323533) (lf 1130493675550572552) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807456308923179341512744) (lf 1107986672933322766) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391789)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 925741) (lf 136351119769646) (lf 925741) (lf 925741)) (node (lf 1712209) (lf 1130511268005314572) (lf 1712209) (lf 1712209)) (node (lf 9150666052579048063144) (lf 7969930269934786052116) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624500363) (lf 3342711) (lf 13624500363) (lf 13624500363)) (node (lf 136902151184567) (lf 139654083887216) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426780905495) (lf 1130512371275055172) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144046262788374758) (lf 7674737338654227218470) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 122058542596238) (lf 16644333688) (lf 122058542596238) (lf 122058542596238)) (node (lf 581699) (lf 7896017206044386557996) (lf 581699) (lf 581699)) (node (lf 1810525) (lf 8707502788712033533960) (lf 1810525) (lf 1810525)) (node (lf 66528440148023) (lf 134153707094086) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 101716168319113) (lf 1117002671837872200) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 8855337980866691924032) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 81373255860236) (lf 7315693605) (lf 7315693605)) (lf 1139548161054572732))) (node (node (node (lf 9463472261) (lf 3359055) (lf 9463472261) (lf 9463472261)) (node (lf 11363716799950764785700) (lf 112162400469046) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 7583965261) (lf 1130517865209397262) (lf 7583965261) (lf 7583965261)) (node (lf 68726792478765) (lf 936849887629803542) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5301985295) (lf 3383707) (lf 5301985295) (lf 5301985295)) (node (lf 417835) (lf 8264925063722461151272) (lf 417835) (lf 417835)) (node (lf 9076798002144061571270) (lf 1130534361642156102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7584161873) (lf 972886383511928902) (lf 7584161873) (lf 7584161873))) (node (node (lf 88255274414894044026257412) (lf 878301994170105896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490495621) (lf 9150593961442522431532) (lf 13490495621) (lf 13490495621)) (node (lf 15101321431) (lf 7969741112153366380552) (lf 15101321431) (lf 15101321431)) (node (lf 140204310421687) (lf 130856380121176) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15772016811) (lf 138551552344142) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 8855401035659521736776) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 12349177868) (lf 7449944167) (lf 7449944167)) (lf 3195139))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424759956) (lf 112163608428616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7718232147) (lf 1130522263792844822) (lf 7718232147) (lf 7718232147)) (node (lf 132507057823949) (lf 9003074039953478221846) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161191059) (lf 11677491246) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 7896107275837910876200) (lf 8389140541) (lf 8389140541)) (node (lf 8120901705) (lf 1130538760896692312) (lf 8120901705) (lf 8120901705)) (node (lf 16577880275) (lf 7674737355146901635140) (lf 16577880275) (lf 16577880275))) (node (node (lf 88859811120685952419553314) (lf 864785697394393132) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035945575462789314) (lf 9150485876150976970798) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123709890961617) (lf 7674737322161552801800) (lf 123709890961617) (lf 123709890961617)) (lf 66528306077785)) (node (node (lf 1062952877763674276) (lf 105564391079976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 1117015860944044110) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 118756651761676) (lf 16040911015) (lf 16040911015)) (lf 3522841))) (node (node (node (lf 335881) (lf 3309929) (lf 335881) (lf 335881)) (node (lf 101717107859607) (lf 15033172046) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564237461) (lf 1130531060959739942) (lf 14564237461) (lf 14564237461)) (node (lf 69826572574799) (lf 114360215797796) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282159239) (lf 13691805772) (lf 12282159239) (lf 12282159239)) (node (lf 12953575599) (lf 8265105207707556298792) (lf 12953575599) (lf 12953575599)) (node (lf 1007709) (lf 16846340214) (lf 1007709) (lf 1007709)) (node (lf 16980582645) (lf 130855037943876) (lf 16980582645) (lf 16980582645))) (node (node (lf 1384489) (lf 900827139937992756) (lf 1384489) (lf 1384489)) (node (lf 48933703852101) (lf 9298239976024551850036) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990887) (lf 118756383326216) (lf 1990887) (lf 1990887)) (lf 9187586568371679461560)) (node (node (lf 131404458745999) (lf 11543363628) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629901) (lf 1130512367248523272) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803303) (lf 114358739402766) (lf 136905372803303) (lf 136905372803303)) (lf 3473717)))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 925761) (lf 105565196386356) (lf 925761) (lf 925761)) (node (lf 5436465229) (lf 1130531059214909452) (lf 5436465229) (lf 5436465229)) (node (lf 9150666052578913616040) (lf 118757188632596) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5167489035) (lf 3449251) (lf 5167489035) (lf 5167489035)) (node (lf 136901614280873) (lf 6420241649148895789096) (lf 136901614280873) (lf 136901614280873)) (node (lf 103367511432038939215052822) (lf 1130531062973005892) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144046262788341934) (lf 114360350015526) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 319523) (lf 16912769148) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 7527136367765052981292) (lf 1630403) (lf 1630403)) (node (lf 1843421) (lf 828744803935240200) (lf 1843421) (lf 1843421)) (node (lf 69826975031351) (lf 118761215164496) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 828755251310133384) (lf 1144024269602144328) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906183) (lf 1080969471202017344) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 7969732107153134878732) (lf 15906709733) (lf 15906709733)) (lf 14093884496544902529118))) (node (node (node (lf 10000375941) (lf 3178833) (lf 10000375941) (lf 10000375941)) (node (lf 134702591025331) (lf 131953610063926) (lf 134702591025331) (lf 134702591025331)) (node (lf 7584096337) (lf 1130534357884059662) (lf 7584096337) (lf 7584096337)) (node (lf 62129722466349) (lf 7305793441184017317910) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1006739465) (lf 3506559) (lf 1006739465) (lf 1006739465)) (node (lf 1548459) (lf 7379508369780556333096) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061472918) (lf 16845946950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507192074449) (lf 1044949475108126800) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99517145063557) (lf 918826688060915747) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 9150395804158429397038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827031) (lf 891813890416492552) (lf 1827031) (lf 1827031)) (node (lf 140204310192311) (lf 134155988795496) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3020201997) (lf 1080981571400237142) (lf 3020201997) (lf 3020201997)) (node (lf 8560262138234951729288) (lf 9150666034429723279432) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986864231) (lf 8707745985290935238668) (lf 7986864231) (lf 7986864231)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 131954818023496) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 1130538756467507222) (lf 1728659) (lf 1728659)) (node (lf 132507057627309) (lf 135249997512726) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3556941843) (lf 13087703092) (lf 3556941843) (lf 3556941843)) (node (lf 12953559221) (lf 9298059825442386935848) (lf 12953559221) (lf 12953559221)) (node (lf 16711885015) (lf 1130534363923857512) (lf 16711885015) (lf 16711885015)) (node (lf 2007157) (lf 108864805060676) (lf 2007157) (lf 2007157))) (node (node (lf 100617059377319) (lf 1080958479508570156) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 1116988373153202222) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976714764496) (lf 9076689871766028861448) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 136905775554793)) (node (node (lf 1062952877763625100) (lf 117659019165736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724082829) (lf 9150593984532266614870) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 135249326424076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260709))) (node (node (node (lf 92368171745412) (lf 3309933) (lf 92368171745412) (lf 92368171745412)) (node (lf 135801968418967) (lf 17046683726) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443285653) (lf 1130538757541249062) (lf 16443285653) (lf 16443285653)) (node (lf 61030076637231) (lf 9076770951952484466724) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1543675913) (lf 14362001443) (lf 1543675913) (lf 1543675913)) (node (lf 1564855) (lf 8855446054063609479208) (lf 1564855) (lf 1564855)) (node (lf 104576584825608356753915930) (lf 7231754255613330292744) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712114357) (lf 8707800060372300988486) (lf 16712114357) (lf 16712114357))) (node (node (lf 2751782921) (lf 900827140072210486) (lf 2751782921) (lf 2751782921)) (node (lf 48933166948361) (lf 9150449851752004452406) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 130851011411976) (lf 1925315) (lf 1925315)) (lf 1024123)) (node (node (lf 1071961176664260750) (lf 136350985551916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132620) (lf 1130533257969762312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835915945) (lf 129751902421006) (lf 136904835915945) (lf 136904835915945)) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p31644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f7618f806f096a0d72453c52f1fb921ee453887aa18b166437550a7838616541eb90a6a18700e404250c1807a0202400c8b710020ae2848c5cf212142fe3688742a17b05dc04350bb8b82102c1a550b9807202021adc31f0b9e0e8c1ad489782463e42245c721112e1faa243c4870a06122a85bc19d010d42d601c807ea16715b434d50b18a1e142c25b50af806e01fa856c2bf03f142ae01b8080a12b0ebc84a50a3863a010c85150a9848e08f416750a78c42192282ac5cf063e0e7c82a50a5862e098482f907d20eb41d441250a387ea0cfa1f9c3f307c61452848c5a3212112be2578514a14312b407e509f83c202f284ec03f0151426e3918586a133014c83c4897900a225a434c8a710d215a240ec12302e51ef63de881ca12f173c1ca90958b46186a849c6230cd942461ca8614a11f09e40b9508d862a00a4196508b8c461a6a844c6bb0b961a6a843c48d210b097c07e5083836e0b3a840c02920d141fe08f85c704c2056a83ec11f0b92056a7ebc5d11fad41ee412907502b141e618b85c5091e0d3283bc817104541d642b87e8a0df209483785eaa0e715f435044a7894e128c28a5071a0da17c2837c85710ed41b64528870a0d707940ac5069862a166419644bf8e8a1a4c2c344bd897a142425f4fad80e23eb2833c45b0975419636885ad0b0d418e01f902ea0c30984829505f8b8a125c1a6505d80c20212145c5d900ca0d72144c28905860a2a82dc5a10ed2186a82cc5a10ed6186a829c11f20a5415e3d786a0a0ab12ac1ae50538b7a01640ad50518da21d843a44357863e0d5a827c19d076e021a12ec06b06b5096612e82bd04b13e460388f90a09b12a41ab467381a6039a337c6730ada19ba825c5bb0be141262d88150a08f0a0413d81a088df11bc28a5045811e029a821c6d10e114106368903f8b5a1c2213ac27504e20b3a81ec0a11b9940ee17e82828e9702845354133823a00b40e281328e8f1d1c2bb874a82eb176c0ba503985ee3e8a81bc267206b22ec3fdc89f0ff540ce0eb81df036202a2818c7450e860a0425c502f811e02a2816c45d0db92236453888ca05708f40735029824a06c4011502783c21a6a812c0150b0d408e2e4834b862e0d2a810c31700ba0d32447c883111d407e11282cea03b048c2eb8586a03706442eb806302e140662f7901782b2405634f8870907f229441f5013870e0db45fb5011835e07e2807c429176140362c387870dae1452805c3ab0c2922ae2e58616826f04747c481368f8322ac3e0885b0a91227645787590f871f0c44e432b862a0caa804c7d9114b22944105007823a04ca802c06101011b4e3c386d2a0070c542c783790655400634d81af059d1b4e36985149fff163c1be85f09ffb1c143cb40b18a820c1c3d840ad815a00240584ffb8a4a0cc41fd4ff98f0a14f439f87ae9fef183422286cc9feb0bec3c287230f5d3fce38086ef0b0d3fc63c087130f3d3fbe16e86450f1d3fb64308863101d1e663c282fb0a721ebc2e982e30a461e643118fe09fd714e47f4c78505f61ec27f3c5290f313f962138fe38cee3ca27f0c7830f2e1e6436885a70b0d0226090803b0b5e092c0cb814e810f022400380868f73118c0108013097612e42ec835a8f6f00143dc87b69fbf18a41e6435f80de0d7a7eec54b0f4a3f6e7a788589fb321743e9c89f0fa50d7e18f84b50bb20d7a7ebc12304ee064c0b94fd58d5a16dc2f94fd38b2204ca23dc3010f5911b6236847b0a293f4611682ce9f9f14941ff4fcd8dfe1dda7e5c22505093f2645288709f8f29bc05089fe8f671e143d94359863e0d62448c45b0a29220645288808f7b1ef44484fc58fb621ca7e1c5b100920cfa7e0c85710391f6e45387da86b312ac1cc83589f7f0e6c7dec5cf1f6d1f8e06a82ce8f7f1efc3f14fbb814227f27dcc31f06b13ede18f835a9f6b17542ee81fa9f5b0c7c7d64fb38276008a7abc5ab0cd920ee7ab883a9f63188c34b4faf8f0a05d42eb85db0f653eb62ee835a9f57176c0b94fa9824605d241bc837116e21627d3c6d90e913e962be87089f4706bc0ff4fa18a4a120a7cfc31f06bd3e767c6854a9f370c7c2ee835e9f33048c2ee81749f2f148422183fa9f2b116c2444893916e20da43ec89310f93e4e3c18798902f229c40b4f918bba05ca7c7c87d11262062421c8b710851f163e2883a8fdf22b43f74f8d9ea2216a425c86310953e2e3e188469f13207442b87e09f0f0b847b7484f902e229c4274f858542184c3bc47ad8f0a1eb27c1c817114e21ca7c0c6e505b61e327bfc6230cd522d611c88b5116e1fca7bec1af03f53dee2e686148c3f06bc332813d03ad187630e856b0c3d3de62bb857d0d2d3dde2b5856d0d2d3dd62e98744910f1f144434f738f0214d433b879e9ee3049409382ce9edf06bc0ed4f6d857e07ea7b5c78305d2199c3cd4f6985d6219a7accf5906153d9e09c82e503a91fd645687f49ecb0c8419185149ec70f7c28a4f6184763d6a7afc2251eb53d7616b8a629eb706bc17282ce9eb33d4440448678446099a408c7d90d3f22943f2469d8d3a15d434f47c78f8e20423dac7b510ce15a27abc88911793d5622d84849ea704fc0d24f51915a22aa7a7c8b711693d3617281d69e9715a443888a510cd3d2645a88b7100d3d1e2138f458a5a152a2a7c3c907f115362a784f10a99) (ReplayFast.packedGroup 6 0x464e3b783b10c3946461cd825ca31f0e5419f518d8bba05c2870d0e10101462e35b836d0bdd462602a88112225461e246855d09dd435e86b834aa30b0cac7c185ee805b00b40df9006a3070edc01d819b20b946060318080a2ff16bc0a74fc5806a0d9c09a8fc5209545f628084baa2f715ac7db5179807602128bbc2e51edd45d62d2814ca2e71f6c43985eea2e3207c3df8134a2df0674042516d80ba172444f516b80c20ebc0405169806a16448b290d5102a205c34f887302b208242f75167807607ca8b2c18706fa457a8b1c49106d60d328b0c03b0101457e2ce90071f1243528aec5b1029d456e16281daa2b30ecc043515780c642ba8aac5b102990d6e032835aa2a701947de5151807601fa8a7c39d0101453601a90d4a23716f488d44038b7a060c0ac43fd87fa141420150858d3e406483e80192109427e2e4805d03ca101481550198b92017434f909f02b1400e0fa8f918bae3ea2737c1f5203111ce737900288cb119436c80da88d711cc235485180b63e42390c6cf20d21c84428881aa297379c0638e76a2930bd418851478a921eec42d5145845a40b28a1c1b70b0d45067c18560a27f21cc2f5506fa0de0d2a89ec5750cd144ee7c185eaa063174c81851398dfe120289bc5cb0b3e1aec30b51358b3e185a899c817064d44c6032807ea25f14ec2af512d86020b3a895cf790e9944a62918792a24f162c358906ea24b16a433451238b161ac42f551218baa3e7a88fc51f0905447628f8514a237163c35b85ef10e21a7c868511987ee145288bc0e301b5400e0179002a22b03bc1a6511383c60562888c2bb0519443e01e910d8b460cfa885c22504a944262e687650c35441e01e8065010144160199068a20706540318082a17f17343af90be8beb41dc1a645f38a1e0fea2b0c5f50ac217ca880c8710bd543fe0328fb8a017019480550fd8a82045a04cc3cb013143ee00287e88ed31da42444e6f9f06429a736ce6f1ce60de473650f981220f8c7ef50f7a14e163c01990f590e6205c86a50f18b760d2a868c05503c616f40ac50a78b1e17ba852c5d506b9428e83a907ca0070f4c801507b8ef61b443bc4e6f86da0d8c737502ba056408a832c5a9067d417e30487630ed21b742c350319ef21d0a815c8270fd6056280cc5d702e1405e2ee835ca017173c1ae44bf8ba612fa7fec5db20613fc601f90a29fdf16f480c4feb8b7a405a7e9c5c120f53ebe0918fae9f030c7487848b786e24342456c6a9214d225618e9064911301748524883862e417a437c0d5205521b608e8fd290d71dfc7f748638f063ff23ccc7991fd521862998ff090af168c80547918efe1e42098c11d026104be08e812e826b047409a4327862a0c9a194c31506510cbe18a832e82bb047c0ae4155823e05521a6c3170699056608f815882af047c0ab47a18f021e823d3c7810f4d1e8e3c087a28f3f1e043cf48138efe3e023c6c77f0f190d3e18b834e8f1f1dfc3c747a58f021e92196c37d06590236409808c8faf204c3eb47cf90261f3a429c86310c120f6431883c9067218c41947d590c61f52002c8570009209642b882490632224418482b911220aa3e6c8890f991eee45687ba857322b415c482f915a20ba27fc8b709fd1fe645b87f890a3220c44a456990de15a2401c86d0ad11f26435856889ff214427f47bb90a613fa15cc803057102363e4808c800b1eec00250bb80ae42ea879c061215d41f602e907c85170c7c145509986e6426212ec31f04b941260909048a05b1e1c81641338b2e04ca811c05d20453f7e1908fde9fcf1e0c7f3435980de0d6236ec7870db906e609281b88f571e143d547af8f0a1eba3d8c7850f6105c6091817082df048c0b743cd86420f320a8c12102a1053e090814e829704840a5414d824205320b6c12302d918be3c4862e8f2f1e0c3cb47958f061e523c9c7830f250d7618f835c8463049c118479b8f061e6a19fc31d067d0a0603682809fbb17647ee4fd780da3f5a7fcc3011ff102c63c280b09f3301c47cc4fc3863a3f0a7b5c5291ed543c61f4833ea1df0b241628284a0e3008c2bc8170869316ec18b907106913eae22d84b683bf0644867415b8b7a047c7d5815a83b3076415f81dea1db1a942f550eb80ca3eda196c0330659428e0738019014d40660c09018a10f019480dc5d51f6d3f2631186689ebf00f41dc47e58b761f947e4904a904316a485141f380c201fa0f7c2fd1ebd05ce0c880630246406c2eb81ef03e605ca402c0630322423a3f5c8050fd51f9608f83170fca20840ad9087069943a601c900482e705cc873c26f059d405e0c0811f1faa079480b50e580be0202871c07f21c3002405e5019823e07943569018a1bf40542f750dd807a0eb482e50db81fa002c03f50d98ba6188c2c34faba02a17c2140c12305023eaa86bd06d0bdd423e091908ea09b1764826432d862a163c1964f91862e3e4223ec5db04f24142237c47d08dd435618a832ca1a7047c0ad507b823e42ec0f5907a82eb01b4091828102e943462c687572095433e09190cea0d7147c2af4f9189220d3244fc11f20d5215609182791f21211e24c84ff108e227c42a50cf84ee3e42866c06b1f3d432e2c785b70d5a17ba847c5db211d432631285149f3701c47cd44af896612ba863c7eb0ad22014437505580de4152235c46b0a29)) (q (ReplayFast.packedGroup 6 0x446e1bc911aa4370bcc90d4de98b6e37a2961c58d25854b062cd92c0a52f174494b525b8836496a92bc52924ad49e62d19278a40f0b949035173830e45ca8b1c05b22c5457e01a915ea5d300cc86a511380aa444a046c10f0119478617891e0a59f0b9c967515380ca454a8cec0352339471602e91c4a5cf0dfc84050d183024342826c31f2099220e02d88828d0f102c35485c103ce188434343f18b560fc28aac04922a947260cd91c8a21f0ebc887501780e2405a824c0492091436617d8fe921b21eba972cfc3104207520b2c16500be068a971c15f2075478629991e0a5c31484223855e8c7318fc31c52df8a5e152296ec6ff09094b6e96c85870f0e08a47ad52d982c61a3c7be52d78d2202c296acc1d0a294b4e264854c9edb3db418852d18a923f6c3d151cd85fa47328dfc541237d4b3e37c8794a59b0b2415e813903ad48060fd81ff011e48028f8c2e523e20952965c65f03b5426e3338fe68e531ca484d51b5860e150405887af0d1a426a87ec30721f90fc602081d302a10f861f083f10a2943d62d3928a856316ec014858f04d6412c26785f521a909ae01490f484d309ac15882688d0b1884342440380a2100a89dc58f21021d5c89d5153873a4a82876c817236937a62c590ec9a2b0ebc8a94d0d9a1a062c0bf8de89a1b34340c08d14a59334340bc8d0a976b135c26a84cf17694b1e31192c58baa1a5a961c5b90ea217c2960c2350269435e02e90d6a57f205c95850dfa1be056295ec7570be14aee39a85869f1316747c451718b3a00d48b8502b80ba40aa7c4c0351f113f4e02e8fd2a2e341a411a9170a04f172402e869f204e056295cc0350b3a401a95bc65f0151409600b90249f130cac7c49006a057172481552b58cd2029433551158d3e229488a907ca5670f3c958c58f06554a1e1c89286a55f0e4495452ad9f3a1e3a955cf8d0f1d4aa61f38fc2a54f010495350c58e7e0a323dec7bd21894a9e2d581d3029942562e69094a54b174c34d51938d82464a951c811200d4a8601b8082a53f00dc054529d8b16060c2f7518d80e2463294dc59f0c314a6601a859d253200b293fc5a9007a0ea493f52999f120caa844c62321113e967d2866aa52f1dac0c98616a52b20440ac50938b52424a949c57d0ce14a4602e8feea35b061c8d6528f808e19ca849c3e721254a36029834ca517188c80e5289863a0c7c1df52878b5249fa942c5b90eaa17c2941c14303a94a062d483a524ff0f9c19f527d8dee1e5a93dc59f0d820ec430a527987561dbc30d4137826e0caa93bc6bf089921fe43f8fc1065522164128884a4eb06fc46948638a4e0b9c43152738c9a195c2c352718b52169c240526f8a7e1ccc07d84baa4db058c2ef480b8ff6202a935c78924d318a428a526781e603e40115265888a196c294845b09ba0cc492984810a9e3fca931c45b0981498622d84dd0905497e0da81fea4bb0c7419083f8a4b7146491452598caa192c2c34f4b8de21c0c2c346438a5e476c7ed85488c73190c31c8f4a90931f1442452578cb610028edc2f123b549563e78864a4a717e41a883b8a4a3143c28584baa49f3b8c6b283691df9424e35e9092a49b0d8c1bd8d3ea497057c0fe4f4b9e9617ba924c62507991cae39582018a7a1eba0fec201058a07f2435c51923fa21aa923c15f051149163489243860a1ec2920c8bb0f4505be2ed816ea47f146c40940db88c6036a91ec2e31f2548ee034816ca47314f47f452378b56053291ac51d0f1d48ce0b08167054d035636c80d4a4631cb43d751db8a5e476a917c51d10d548b61588236a457183c0d45229878e0f62913c6f90f2d48960b3903aa44719643278586a4430bb4906c5332419487e17687a2a41f14d4907521da3ae12728ffc2e923fd486e33c87a4a433089412b503584ce40d43d1521782a609928ffc52323fd48562d6833ea427175c0b752119e9e1e92451c7c71145483e33b87a4a41b1c4c3d1520b83aa48262d5814ea40f04e412a520588b612e2901c3c7082148060348022a3ff19747c951fd9166214c2a2512b8ba644aa8fdc5d906ad47e641d840ca3ef14d41e391f2a3eb1a0c3d251f38f4a20ec20851f18592075a8f7c45b090147b616281d6a3d714d48ee51e98c8a2a528f3cfc31b7d47963ac87c3117511a62348514a3c70d0c24f51e18e3e1e8a8efc0ef04cd477617891db8e2a1e8a8eccf770b9618628ebc84b117d475641988b2a3a70f3428a51d183aa06cc33451cf890a12040239064a38301148e051cd82be07e20a5c5a50295472e0378fb8805b167401651c98b4a471e01d814ca0170e8c80551c58b92056206ac0d50461470e3a78560a00701a480151c181ae039a8dfc3070f5d46f629c87aea37701ac80d51b98d7e18628dbc5b1074a3e02737c0691cdd41de83b9022a34701148d151b58b3a45328d9c2cf23631b5411851af80da09dc40e4253808a16bc129814e908b211424c51ad8b2200b2048c0911fbd46ae31581b8a2e716442db86ad22e600b2867c18d219d128625284a10a2946a61ed85149ec70fb47b151a787223e028d2c24901cd435e2db86ab080a435a8c7c5a3074e3e060218f80913f168c8c745c38b86227a8d1c1990b4a4686124814ea33f01bc7de519d8b3a0caa8c8c5cf2321466e1e4862ea3330894143519780ce40628cac55d08a1) (ReplayFast.packedGroup 6 0x1d1c76a542b803a003c053542985ce1c143ca4fa1867a03947d054278a4a10042878488a67b15e42e9933d00455096279849ca84702cc9f5542187463aea0b5c16b02352c86176853506163d248ee4acf959e2c829e8c57d0aea1d220b5d3d1053605aaa0fc4dd08b648961988fa082d705ac10889e081ef03dc912541d8b4e19aa567c211159d506e46087a4a833049409181faa82f16ac335541582c607f2a09c6750f3d504638f87a6a1071e2484141ed83da40eaa07c45b09ba50362928331090103c607b80f10045502ea01806d03f14f469e8811aa7db0bdc9f6524b8222492a9e8c2df273e4f42136c15304d905ae0b589faa813182c22853318f0e4cc2a03c03f00820962a02ca8d147a1c54548540383fe07e42eb881ca3570b9c91348918a4a22423a5c74b13f5024e04991aaa80342bc01b8011014d4e160599384a7d34c7c04053d1a7d205ac08d829b27a1477e38b91dea3af475c24c53ff88c61452143c2ff050d4ff6454878ea4630c049185303844a4c0a9a5c2550b564d2a9fdc1a10352018c7d453f9a67e0b3a9fbc9fb27eb081c50953e9a7d2046a9f9c077021507a61778f4f0ff207a440053f189be3d529f7c05f00fd4fb616f8310a7d714fc08b53e985be4e3a9f3c5311126210c9f2c41109fa12729f1c60d0ef54f861e8919ca7bf14941fc53dd8a7e03ec08b53db8bb21d129ecc2ef05e62e429ebc5db0e894f5617d8310a7a714442838482a7a34f44103820b15514f4655b821116214f3e2a08f64a75b172c9d6538da15e00dc9c653cd8bf21b1a9e5c41f23ed4f2629a91f290eb21f443a53c380be018c0fc53718f0646fc05885410ba64dc29dbc29b271d47b68f68310a7630b9411d93b6a72715e42bf8696a72314fc07c8116a5070b9438186630f29490e32e86c49d17062c0bf8e8a82d7046c17c816a9ec314f4921416b82d6046a7adc3b5010d05ae9d88f6127260a6c14781af272205ac2e8928313c201dc6048d7b1eb6061c11d8d30a72306bc8d79337103a4d0408b801727864e4428693c78c464c525c5cb8f0e262e2a9c8d39120394f161b38d56a787001c00882e5028a075c0ea866501513d861728f61277f0a6c1884f61a76206bc0fc80bb27264a0c4f08077277e30247b053c180ee34ec0c08d7aa5070b9494153bd80f2135c08453b1a762046a98fc061263d4ec69d8829b27794efe69d81791a614ef64f0820b142534760808d1ca7771afc1dd53b9819230aa9dbc1cb059d4ed606480c31b294ece0618c44a56f4adc0ea53b1a726046a9d7c5fb0b0d4eb62e687b2a75701dc9c0d3811a754ea62ed806902e14e9e2e68744a74b0bcc906424184820b3a9d1c4eb1d95438e02f90e2a743018407e5283a50601fa9cfc2f706214e762e881faa3e305148f8539b80be045a86dc06121b54e6600580fca72f07fc0fc85d7272b018c40e5283a15e4a0a9c9c2e506214e463c39344a71f0be4188538d802202a27c8c0631f214e2e184811aa7130c0c7ad52ef8cb24bba9c3c3030d224d549a0538581d2045a143c73301f60a1a38ec71b0e3a44063da9100a707021c6a4416f82de3e640b6806d09794e06698817d1af54dde03b8d488dfb089437e81ef0f0e4dda9bfc2eb06153ebe2a083071f5d4df6164825aa6f70b5c3c653798e7e1eca3d0c65d259d07a60f487a0a6ef08940f782fd0f124bda9bac89703f94dce09c81d8a36b02c434491b4a6e33d947f05355860a1a540fd85db26213ebe7d7935526213f9e32d8fe6a6df197c0eb51f58a6a47d294ac05925294db6309877a91834c14460536b8c1e1b129a3c127268d4da63c481b3059d1bf617281450dfa09529b3c05f01054d9638591be83d30adc0f48264a6c7089c7ad534f81764d3a8ead22f23aa4c2a9b0d0f3022d4d7e03480bc8f7b1b3c3a887bca6bb11147fd535b817a43f27c7cf8f0c914cb6301814526594d6619883fca6171474322930aa6af188c0eb4faf82ea3ebc03490fca16715ac8595355a0063ebc0368116a6a703bc083514385920afc8a1535185920afc12a534f8172008a9a6c2290db91ef63de9104a697095412b804502994d2628e8a6aa68f089c011534585ca3d6c7b882290b0d4c06292833126021202986c6030d991cf639e930ca68708641098aa8a68307ec99b81fea67f0f241e581b8a67b06d4101533b80860f0a8a1cf7122860b3a99cc069211d4cde034881ca66b04e40d153338c1a1b2a998c229059d4cbe18e831f07714cb619a87070b654cae2b7856b0e914ca61678f710366161a993c01901f94c9636b8586a6470f0c1dc80651f3d4c86031816ca63f017c87e531d835e0b947b081d4a6370cc41fc5319812606e298bd1bf254a02c298ac2e503ae4c4e11d82cea62315043d5530f8d2a161a986c7370b0d4c2e0509309883e48a2983c1b323354bee06e86df09d64bea7acc2eb1eb14c163e3830a8e5b1cb48df530385fe0b3a980c50f07f148d631d9234a5ff4bac36252fd866616ca97dc331090d4be6275877aa5ef161c393816905094bd612081dc8e6301dc08447278e4e1cc42c352f381de0422978c13903514bbe172814525db06bc0eb52eb8d161a3c2c348a78f02229a7b6c2f71ed90ac61b382b0a2770e2489d50d786da435a94ec5bd2539459601a91649f8b16747e2518b8b76462a239c37908e5))) (q (q (ReplayFast.packedGroup 6 0x44425e54d988c21452a6bc6df0ee15356392872f244550b6a1690aaa5f31b7c97c54d38e5e49ca806c5d92019534626b810aa99f0ecc85c54cd8d0652523c8c2db0f21532e2b585ab27f55326275844aa98f15dc83954c585324b8a11cc0dd0471530e7a89234a1370ba484d54bfa6fe202c13454b5827652d2a5ec675295d52e617482cea91b0a64142543f827a076211bc525080208dc1ff53af8c0a4eba95dc1d50c46485e2d58668a1b302541e648a9860e1e147b888a91f251d2e00c8013017907a60f4811a846f0cc422841e983d21d2c0b5823713c206bc17d82e10f0a522c7b882cf242e06bc9aa80b1237e1a4c36c85870462187c09e8019001602a40ea4237846e07a43a5852705c20bec3c28f71247a22a63289370846f27840f4874b05c252cca468a8d02d628a451e822314260bbc54782db0efe1b942a092bb287e29ac9a494bf1fd2436433a8a77035602dca5e87f3115252e411b54bd9126200427d9494a87f0b842a094b3151a05ac514822314260bbc54782db0dca2424486943f1fd21a3432f91bf0d120764094813d046e161c3f987350ff2477c540543fa97e284a95dcfaf0a82284c484890d02d650fca5f8fe90d1a43648df868903620724054929f257550fe1708faf0a8252cc5098909014a028ca5f93d51fd21a3486c91bf287e1a240e485410f0a1494a5e94c108b611743a454c18a4a14541f18488a97f083c54554b98f2204a431881d8a577002c00381a326b6181495d80fca1b315047f48689237e1a3417082fb0f0a3dc416794b9242e196486c54bda0a21b4444a870924c218149f481a2a87f039c339943ea97703742445353899e4d4a86cc541237e1b6486c54b99ee20b3c0eb92170db204f42c354b7807e039aa5ac0a503a952ce17d94828db71b6c231823083d32a440f489e0a96308b414254af82be0bf47be541b85da506a81bc2f128221c7c0779036a95b513c06680cf1a11529e6fb9491818635b2a27cdcf019235b20f4c1e9023550166b68e1901fe393a117c787045e0b3a90bc583004208c28f9c019001602a20f4c74b03d20bdc0d7816b1452529c546948b147a50141788223289e2a3ca498a8b292229ac21b8a770a6a511c33b83c7117647cc3fd80b3242d513e17882db289d52ae32e94a98a4e3e4aa53c2e1290952961699488a82314cca0854a38e261d62a50c6110d89527e16d9234a93b21d4324549b8242048c0d0549983b606cc35041e983d2046aa4bc2f9054e0c4293ec29706212d1e293927c83d327843a582e105f207a4a41948d168e284c548940514ee02dc34185350f4e22f43e29495213629aaa4ac3c7083e1042a49c65d28e15246170909aa91f04ec05281d8a91b1d2ca45c2e128ed07a60b581e9145151be077946e83d31d2c17c82e1062251dc1508b47151e284c5488a3d151a50143bf82db0dca088c13387a309e213ec3c681e911515226176830aa8d3201c7a7920c8e971d2c4fd50fb862e43eaa20c42b0819495e18e83212856495a9fbc44f1b9d4bce22286110d991d2e3a5811aa42f485c0fc47f78cee1e7a3a5d3f705ee4bcc171816b13c224344848a29290a51dc16c8a3d044651a496b8fe7152250143a58a6b14ee14d420f83c728e218c432586550fee2d9c11c823701ba04a429387970dde3fcc97585fb02c61b2c0d1844b24fe0e7493087470bbd1fde17887810fe61fdc7a787f910621e9c13283d90cea054c27c944103f5521e3688744a90b0bdca41c2a106214de61809378a903173c2c3547f801219caa3ec6f70f2551ee00380bca7bb0bfc9ee53d985c60c425b3c6df28e92d1e9ec8b4705e22d9aa3cc2e328ef0be414a8310a8eb149c3cb54738c6251c6293923ca1f7017487d91c4a8d751ac8e6546d8cea18c4362546b85924b8a979d2f302354fd622f845d0461024e0f88092a5e72a3c97989e128da4fdc17c946aa1df057c87793f5248d51ae18882bd057e516e97193f582224732979c9e113f64fd497989fa84c7054c13152f3a5e6516aa28c07301a14bcea35945128da28f49798a90a8df0bc438f903723c14bcea34860f14ee14d4979946f0e161c7c3bc84df150151be17c8311057e29dc29a82c105e2088c484890d05ba51bc3f9882d046e4c2c0948a6b034214940a9816304ca1fec45d87a70cea07fc36286cb022a49cc1ee942ea5e7088c36f87730ef61c2c26184eb09be51bc52e8a810fa201e4979546f85e21fe47a782650f4e054c33a8f6ca8db51b49fb4fa58b4e3e92a36c2a1052a27eca28d45128d74b5ca34c217151551460b58a2905ba50145488a3d28a22a3213ec27d03f1519e33a8860a8cb06bc7b7946383ae5186020945f8b4a053aa2ec22d0dda40b2a2dc16b145151662d281d8a6b311149ac54578df61bb498754558ba24cdaa29c6fb0ef55146178944f8dca099c8f58a7684cf088c45c88bb0fea1fec3e1823904ce04043ac544d8072039aa25c56b0e1151263728ed2a88f0bc4907544580924572a21c5a10e1151060d58800a87f004c9ad543d8016004c03f543b8df6161aa1cc1db03ae50de020917e97230c8c18e8480971750dc5c58b90a86f50dc5f1871717c150de38a871f17bd50d633b85350e263d3c3cf543385da483a987c693261d4e66a169399015550c612b804504a950be22e8514a85b004400380aa9dab) (ReplayFast.packedGroup 6 0x33476344398eca1a1c76384390ebe3b4c7598599043617343a780370ac63b3c2b38e6b006a41a440a881b0d3e223c40c81770c26183c0ca915f1d1a06ec4428ed1213e170c75d80591fba38f2442c69f0c463dfc813878b1d761ba48dd8565222637c240cced30ace39ac01a9069103e1efc2cc8885115a206409a48ad9da6159c735803520d2205434f85cd0256455c74688ad1da2427c2e18ebb00b2402c25a8e3c915b188c35d929b204e5082442d15f103305e48ab8e8c8acf066c95345638eca1a1c76384390ebe3b4c75985990e9e1ad41e883271032206c43e888f110a19242b386eb0466158c735819b28bd158e3af87650ec63b2c7698eb30b3210e43438ec707a20c9c40c887d0d6a22143248563102a22942e6915f02ee05e47468281272a38f43999163172922160dd81c1239239aa343c4390eca1d7c7698eb30b32086c2e683b515be186436086bf1d9e3b4443f86871b6d21fe1eb802f10fe22b2343c03722a64d9c75d8df1217622143434adf88721d947598177033639ac8af81bb038206fc7678db707de02b221cc7651d661d8c76585cd06c25582217cee906ca3c1209bc7630eca3b2c09b85a30eca10e210dd563026f10bc2cf8607026e086ca3e8b98843704dc304859f0c0e086ca3e8ade8437086c5cb41378eca16942cf85a3172e04dc7598ecf1cd618ec31e8f88826f2e5c3b1875f0eca181c2d2859f0b4610bc09b821b16dd2e568058eba96df2dbc7698ecf1cd618ec11a8b951c22557429284810802035ca5b4137846616247598ecf1cd618ec31e8035026d559e03190c2aacb14942004b978c0e1804304842f2ac62b6c10c8b969183230490f55638ec61d942d186071d661734765956186ca0dfc6a490eb1d75557e28f8480aabb143c2828480a3df147c24091ed8a12157a57cc43b086a2eb2217c7650c0e182457c842e95ff14942404af9810e4dda217c119085d2a8e03c8ada887335241bf8eb2885f1d8c3af87650c0e1694300859f0b461824ab0842f08723b2c767863d03d22a8c553c2e123d92a8e55184c50a4a47bc5534453810e35da21cc7630ebe1d9430386010b3e168c3049561085e2b6c57f8ecb098a557457c442f885e557c56d8aff09a6557c56d843915fe10b4229555faabe10e65698ae709a62ba45698ae70872114e2298f1e885f10bc56d8ad32abf18ec767442f810e10bc03c8d77099a558c572442faabe3bbcab3863b085e1134772555faabe0dfc1bb95650c76559e266851f0902116c57c5565810e11346b3555f810e557aab1c51f23dd5586304875f0b3e556c4f3555f80f235daaaec52523dd556e17187949b9b374c2ae8dcc9eab147c26d8f54a19349c4334878921915566111946eaaaf0b5c96f9305a60a2192aaac65b28f9554e26a854caaa355441854fe785c63f9aaa8d503101d553e184950aaa9b173c1ab4fed9fda5222330c6610e021e6aaa5c2d30615552629584c70a91551e389849eaa8b0bcc74550ef852a43ba158c0530561446e0c0911a8deb0ba437a53498a364d228fac2f323e94b0601892c0a52f168494b5201804e39da3f2c05d0fc945a62de9168a10b019c8424753a8324802390c7530e41417e2ff905ea55b146c9565543866e089c01151f18b4247c2908c52f24221522aa0cd4f06f235baa9fca430c862a72a9ec2dd0f1954ee28d8922a0e3048c838553988ea095a681c0c30182031c6814cf9819e033467c55378022001c05355358bba161aa98c4d509a62f0a689d5311a2603246c85533850212daa98c0c101863412a97c50f0a0a1212908d21110b154b60bc81851a6954860909520aa5713ac1e0552985da229aa03d407205d089e22f8226aa1f01e408442298452543aa93c3811dc154965f9818b1915134658584d115c1548e19185830af21d142605521824a075aa8fc5ab0ce15476a8e89f1041a27aaa8ec213040e2822a8dcc1d2a3303245fd4ba18e2a1c7c5d055179f1a1e32968c715147533f667e80cd1a813a2e29792d09a673a2ca8b81811a65545e7458d44a52715bc9495117a22e34dc0bc8d2ca22f06140bf8e64844f089c88b55158a36279aa89c5730b0219c28e3c5ab238d54261249508aa23146c28c8a70aa1f1bcc816447189aa13242698bb888d311c4234532985ca4ca2a86cefb1e360dd46b154b186021cdca584b2987ae2ca2989c2d505ae2802896c06522f1091612293129cc31e14112912c9a533b34694817d031234ca694cd29030639829bec5a50b4240cc0ec81d7007e4df2a85c5430235541e2d29108953f2a7ca8355099f86092c2435507aa0e082c1038aa0aa0f2c341088ab2aa0b06048e2550390a6153254fc213041a086454f550189aa1d6aa7fc4d300f210ec1c554fd8a561262993c011264d53ee2c185790e9150ee376943aa8fb149ca3e54f9a84a204aa77d4ef022d53de2938ff30f2d08e636f823884df0b3c13781f8a9eb16bc38454f3852a0a6c11854f18b560542a77c27f059d53a6183872d0e5603f213fc27f29d153b601b902ea8f70024a3d54eb829e004c2b78230a64b3d9499285148deb198c37a8794a9d30364a73c6d90461533629a80b7299907a6545821d03d150461789410a9cb14fc83354e385c649f617a927ca9c30b8c5a354c584565312a6fc2d70f1d5376a4386d12895534e39294d2a9b7)) (q (ReplayFast.packedGroup 6 0x2cf6a5b8177192a16f402890d321a22f0c6c485d32132100c0f0919720c203243c28871114a158c38b871f0d3a302c14f813905362cf41028ba8981732540cc8c0f0222469c6054c0f981e469e1f886cca32f033c66550999b1217540678cac987f092ca7a4bc382ee01442e194b721a236242de933510e2032461f85d50ba62f0c61a8cbb20c230e60888c54978736240bb94b70b7a434402885c3266a21c40648c3f0ba62294869840303c232546c682cd05821e142b1869d0d7a426461c83a5236e309c0ed87170e3e412414f8bc29873434466b951b18724184047919718ad42662de88512132368462f4c3f914a16c461f8c23236e469c0478cd3196e4064428806718b54cd60bb80510b8636242d88049063a52dc64a81991b1a1e2428987870a1a141c3c181212ad655a42e9900d19ce32dc94083e719a619c445b933519da1d84a7a5569aad601442e18d892ada1754ab4556d9b12177c9578ce6aad71acc94e55699b12100c0f087850bbe1a7435186bd253a33aaab1c249209155863c482cd058e1e142ea91bb03f21a82aabd1b72502076aa5bcc9503323392a40c7870f0a1d0c3a2848d04be428aa1bc71319ed50864cb871512fd428e8518562a6cf1e243c3831f29014b163c485130a1a141c6538c97063e4032950c7511b3611d46484c7198e631bc63892af18f14a6e3c487852589489e6588c9d19a617546c451e789521d328b5c3750702325a6e6c58b0d4a17b26e4c67719e13716667837517f536fe65f8daf99560da46044dad9b5a2fec6588369193936b66d68bf506e6325a6d6c36506fe2fda6d5c4ab239536a66d38da899271d546494da996722da41028ba49b4f1ab46784d9f8f121e146cf4da18222310a6cfc5d50d41366e3aa8c889b2704440fc4d8d832e32526c5c5d30d4136263c4878702420c742d885869b0f1e243c28c6d190616f486590a7191e1a8c9624d8599ce432c6504d1383ca40aa60eccb3193e0da45fe4b1d8b1e163465245518b9205e48898811257106a622386bf015a06a46ec42b1832e021a0d4c1a9088e02b41588d088943060402e90208563111c05686bd08921a8c84382b10aa2017c86084a1183a37246d68dbf0b7606042c78b1c983b02b4250858b1b9636bc2dd8181163b17bc438818100be406400480808943017c86084a0959707048034551856211248438447015a1af42a88aca894312841b38371163912866dc837d094115468438dcb06ce0dc42a88b1d8aba36ea2a8c03d067e15b428f8c2b1bae154486084670a2a00441e64acb888e02b422486a3163a16446898acb183a364a689cdad183b07044f94b1d888e11243518b1d1b5a364c6d08acb1f86163c6df4b1d8d46162c58e8da91b1a2b2e02a8aca963b162c22486a30b762c746c48d87030200ec2f78871114a15748028d9110a2361258ec58b0d46015c6d78acb8302078c81042b18892421c22380ad0d7a0ac45658da3015a27cc0e08ddc95972b2c1b88dca959715746eb45578382367a250c55d1b890ac6031803b031e020a0d4c1a9088e02b435f86bd0892105c35184a10aae2b2c2ae80ad0562062c0298dcd1b56162c810820713e50ac60c58053056227cc1038b1d1b5a369c0e08fc31b352c76810858b1bb92b2e22386bf015a37622abc375244d128622380ad0d7e11245658b1d0baa406c1ab8011000e14dc7ef8c1d183e12846e8837f1a2636f2250c557094130761c0838909b614dc6dd8c1d1a270cfc2378b4b8b5a3d5258ecdc70aba0e246e24acb8352111c05686bf0d7a112435180c3159637248dd8d929597030c56591bb1b292b2e6d48dc7030201442c59021040e083408c8b1c8353111c05684491f5a372c22484470d7a1afc056916b1bb20dd4039841701862b2c0d489f3042607041038b4b0aba344c6c382b11f86362a5a5c44903ea04645a541a980e6364c6e68e6f0562479c0d44acb9bba030c1ba89f304264a6c0c6811915954a6e10981c1040e361c80181f51cde0a545a5522786e615746e8516b831637628b1c29d273d455e219863b2559440e2e585d70345437e2de85f08be714942f98488a04316f486f427d859209f27bfc2ed0a36555a768c679114d39ae32f86c89a2b0b7431e92ac97330b9c2919226972f0bec3d74b958052165486a4b6f87664a8256fc18f215d206612594368ec71d8c40c8d60915b0f3c22644b3896647ea442c25f20f91a1e3438f051dbe0ddc78548199dbe0dfc78547638ec635dc1b48eee8ec70d941b98d548d0f1a1c77783631e3d1a1e1a0836b085d10e63b287631d9610e440c8361110a22b43438d491a2a3aec1b58ec7231e36dc9b380c11be11a1e1b08686915b3b2c003803d1a920e141b98ec71f7e3aea442c81906c210e43b287631d962214023803d1c2235241b98ebb1fba03fc71e488586c222146a4868786e63aec7ee8686910b05dc1b08d150336065475d8e6b1d1a0dac2e48ec724fe463c7678db702661f6434f911321ca37c240cc765087220646a48d151d761d8c76583af007a440c746805d0b92221471e8851104e1fac043808102ee017c0ac81e31be1221621c87651032352401e916a903310e43b280c91b6e463c0678ec688731d943b18ecb087235240618df10206044471e4687820638f22b3c1051c21158e2e4902088731d9421c8db70d0e) (q (ReplayFast.packedGroup 6 0x303e1b7837319812d263f48b45850636fa5a1c13f0a26141c5a1915507f61b04200476991161fa4141813f0a0e14445a294450ed236b25a2c2c10a0e0b2c28886ff090a1dbc12b4b43859a0b04965488b91161fa41418c1d17fa32cc1b9836f1b8a178e2f18cc2960f45ac5fb836717e9222e14187e910f6222c5fb837106ce2fec2f18bf491170a0c3f4887b07020dd41c48c970bc632c243dd01317f20dd465647e986c2179609f80868bc704fc6cf915486ab047c87d428386c20a0c1aa813f22590a0e849828306c20e1c1c485e30fd2062c2f247e98e9e1fa443d875125422cf467a487b8a1a0c7c09085070f12144c2d8900d19ed1fa63a787870f0a32742f387e9194d179e3a7875119062cf465245e5863e0d0409f87890a2614342838121195645542d894451b123f0c0dd8da9201a08cc2da85d5079e17942f38cc719a633bc23a8ced0d9e1bac445869f20c20d6462d45e79b1216d460780511f860f3c09f9155037621cc438887b0d3e179c324c6210d4a19222f3c341186e143418f81210a0e1e2428985b1201a4abc7a18cd120c20d6462c45e598e231ec31086a5293a37322f1c283068232ac09f94451866092c23a8c8886ab0a0c80c8361027e2ff45fa9155288a3f0c1aa85e70b1616342f185e517fe300c32f86ff160d0d56090828317ea16c46d48bf11b121754600850d063e141c3c48513201a30141b0901917fa2d0c1aa8bf8968736242da813f288a08cc1c186ab17f611d460187510d9e1bac4468873030217b21aac13f22aa16c416682c1255e3e040ed4283863e1e2416685130f0e143416385070f0a0b2c09083152126163c1c082831b5240342c385b50baa3f54026806f00d601941aa8bed051a080c5f48bf1180a300413081eb023e2d145a18b4902ba19f438c90c69fab424c1c08361181204fc8bc4283a1260df41c083610b5e16ac2b5858f062a0b1c165825d22f60134037807100ca2fb45f88bfb17fe300c5f485bd2ac2300431081eb2282301467982831fa9450608f86cf04c215a43f5815ca13304fc042509399ca406609085a526cd3f563c387850bb2479a6d4c7890f0e0c7ca9a4da7863e32fa6c6c7890f06505c33481d3079e2f9c01792b09b1718d40018868997311dca9c413f827e063464a4c7f8f0e1e142ed8742827f04fc6404c3f870232e463a8c1718fa33cc63f8c3f258533ce3c387850ece1fa265cc31f07021e24289850d0a0e048465c8c7f201a16ac2d78c7918fa1acc9738757228132e61c0858f250a30fe4398817028130663c3878527b5302e1b39104967b1e1c3c18c3e827f363409f8c088fd31764254874287e31d5c7ff413fa96e04fc3f388171b523254a5b813f0fd21a7c4388b3d06ea30644128563091a05dc064956b07e222dc6128c0b1b150fc6a5b81770a26143428385111972369c6798cd107e24b526d3c74f1b120d04a5b8c95033205dc3c282910272302c3a3858d0ea2177c8c58f432126332a679cda719e6462c2c68c251b170fc46744cf3998a0fc460d4cb9a96e32540bb904b0ac2163435b8cd51816369c6644c19982e11fc65c8cda967b04fc34f88710fce205ca5b85bd192a05dc3c38783167a362c6d483251832092ca7a847f0e9e32e46609227070e3f5265cc10518a130666c485b1063a1e24289850d0a0e048460c858d186632e466a83870d6e40342b0875519e5362e6c58da9995605062c781409b17105c3c387831b52162c619824b29ea1d3c6c5856106c20e249548cd09b5316f43c387831b52092ca7a874f1b1617b26d4c5bd1b524abc9548cb919620d8495e4da99b520d841c8956b196936a62d882cd0582141c2888f81090a076cab14b3d827e1a7c43894b70b7a32540cc81770242305c59e831d009216c46c490191832369c1d28d9f25020a7c14d90990d6617b46d495610ba632e43a88cba9b531acc16682c703f61b146d481e5142942663c482cd0a261434163850719d232d4ab0900d03f6339c3628f430d5a07943a88b68a033162c2c68cb919d203241c988211849306660c83870d6e17ba60cc7890a2614342838cad199240342ea8ccb198e1d44607c6ad0bd92cf664a8c17027e1f9c40b94b7163a32ac0a0c381211904fe02894b7192a06640bb8b3d06c20e1c1c4838106ea303c60b9099027e050414f81390536306464b85c3203130660288c19186f43442e18c3698330c74028840303c2048494091b70b8636a4ab080c9183136a63c485130a1a141c6768cb70d8a40346d4875119dd426686885c3186e369c64b9019aac2328a6d3cd9f209130de6638cad237630da6cfc049059a0b04aab4d8b8d46369c94d8cbe9867162c2c68ce919924abc65c4c178f0e1e0c125876d29e9303e2e19226967b52dc64a8177167a303c65580291785303ea5b8b3d181e42640288177296e2cf406488710b86434420181e1194630cc60b808f1b16418462980671b3e406464b4d8b99461e243c28d8b194d4266a5b8b3d181e21cc40b8b1d2119303e58e81770b7a17bc10784029787163c3c38783049653d43a790d51f06437a59ec05102ee170c5e18b3d019e331a59ecbc3296e36240bb8c950f0e1e0c2e980c9232e2cf4ab592c3181642641f88c1b181e309284cc7870f0633146748c0f8d6e470ca7a4c0b8b621e243c1824b027233a461283f50ce1) (ReplayFast.packedGroup 6 0x18ce2e885a505061e241668787058e048435185f90c660f441e9888518f207ec0f28b528c672f2c5d589a30bf2161a194c05f22a10c9e65580030ed20c5c141813f0f121e1c3c1878502420c9c01983290b2a270c2d289bf07a22b4c5768941127e2bbc1958587102a16d42fe85cb0b9a17e45758ae90d4e18cc677870d0f69270e19380dd0a0e14444e185af0911270e1948595064e00cc0018769062e0a0c09f87890f0e1e0c3c281211386271466183d115da250449f8aef06562ba43198587102a1a9c2da869f19be1ed480e85d318ee338c38d907c938b270c19480030ed204fc4df83d10d622ba24e1c3290c62000c36643298006333419380dd06524f4a4a4cceb110b04fc4c74329864e03740018769050604fc2838511091216bc1948949110a270c56984eb15d5270e09f8283129222144e2841b138527164e28add09d22b624e2c4eb09ce2c024e1caf309d62b524a4c4dd09b62b4c56c841b15a922163a78283027e1e14442894913862b5c2738af708362bc24e1c7850e262b842738b0508362bd24a4caef0e262b92442c283027e22149538949019a309a4a4c7870f0a42fc63f874318ee174c84f8cde910b1e1466e90bf1e850ca63c487830b7643dc351866919d50c9e0018769050604fc28387850a2231441298481137e0c9c01783d315a62504577832909d613742738815102e2bac5728ae70d3e21cc3898949138622142dd8473084e2b8a4e1c7890f0e1e0c09085a50b0e17342fc86691e8525261418b09138622163c28ce318fe1d1c4428c76864f26fc09f8c5104a61444283848100061da41418949138a272c1e88327102e21cc6728b098b761ac485349cb827e094c4a489c50506325402285ab19ba462c4398871102e229486a83270002107c87849c58b1e166467049499386252409f850d058e0edc8c1939b2185252609f8949254e033c5ff49c38b4a0a0c09f87890f0e1e1409083d115a6250457784eb09ba161c5758ae50b9a50da4dfc0031999263e9538c2a9293033c5f34947827e0f441e98c4d254e3032440c60d265d000e00184c3027e2fe444048c383162ffa440c0030986141c288848084d700ec09f807e80073254001826b19ed1fa6283851129751ba63c387850bb609e43a2426b99b6305c283851109121d9c3f48283027e0114124856b054e09e48ac826b17fa31dc0bf948084d7302464081832901000e3f48341192a22040018949077d000e4408c9500061a8c2e287e9062e0a0c09f8c17076632ac1358bfd1806163c3a885eb10e621c440b88a51816220c5f58bed0dd20112135c00319561fa467285c50506163c13588c2910332540018cdb110232aa461c6a30506251c2f5488191021fa4351898f027e230c60b85c5062e141c28886e9008a1222374c58f050604fc2b585ab235e05046018ce918fa42347c1929c8283163c36787510bd621cc40b888d0282435419386e91b162ffa4c7cce50506171409f858f128e17ac4398871102e22944418141010e2fb24a4c5070a2202242404057987a328402b858f20dd230e01d83b320b9000e00187e905061e243c28ce519e232ac2c788c319d61acc34e869703c2175c2508c80928f251c38c48c38b1e0a0c09f87890f061e1495385ab0cd230ac1e7802f0656205434f80c1188a39bc34e8c8103c25412001c8810d5a000c2b5888119b6251c2e287e9050604fc38c8b1d0bd621cc64a8817008a33d46558c0b18a1011602291a091031fa467240039186000c4408947982e3252440c13f02421e1c3c48587001e053c81287e919ca220414186ad13260ecc60448818fd21c6409f88810d5a25244e28183052620746404881827e1fa403995250d5a2522001c7e90b56000c67586a519c9000e3f485af0e3216ac2c485c50506000c66e85eb10e2229444190bb18b2044461e40038fd2230c2d787190b12171418b8283027e18840018c9f194a17ac367887310e221a4452811f131e251c4418c6f0766314c8d7952480071fa446185af0e320a0c00184df09ba2efa38ccce50d0b1d4467a40038b5e162446187e9050604fc67286210b8a0c5c3c285eb10e2229444088832176000c3da86cf18ba310403389bf0e322f043428b09076607846018171030631f24dfcbb7251a0ecc60140038b8a17ac43988170006270c4c792b109da0f3c22748c38b8a1c2c3f48341062e0a0c09f850d0a22333c64e84b70b1e230c2d585af19a2335435286210d9e1d442f5887310e221a4452811f1386220c63a8777235e315a461c58f050604fc3c485130f0e143428387830f0a1444090858711863344953866925aa0f3c01786ad0656272c4df88170e2644fa461c6a50c42230c4e589bf0e261c6488047e98fd20ec4607c5070a22120409f8bf984a64f4a5fbcced04a6313a5a2cc4d04a633a2445ccab210233d23f4c7e9168a04fc2d2888b05061e241668787058e048403b893d0b0e17440fd8b4319012d260bf8c80968b04fc2d2888b19e12d0e0f28ab48fd304fc7ad8c0885070d843f482831f862d12445c5cb23711da609f85130a0e0fec95383f885071fa41418dbf0ed2222c09f91a304a61fa414183611b1211dc2e68b4907d22d0c3ba861c96932fe45fb8cad070a32c23b4c88b0b4a0d8409f87690c3a186c2e58b43254e2d248c786c897f3303c5fc836b17f5))))) (q (q (q (ReplayFast.packedGroup 6 0x4a9c0668be68653092c038432790e62234375426b819e302409f800322aa18c416682c103b61434163863326c105061d7808680e3011424240038006033c1934003800601c480c8cbe80e30d2c19384170ed204fc090807104d605045ff8bf5254e16ac3de83d117ce36a435185b706522fc20a0c141181d0f4618f8327082e1da409f87890f0e048495385ab0f7a36a42c386a30b6a17546118c7b06530604239414180ca00ec09f814084d701c418f8327082e1da4141813f0f120b343c382c70a0e14440908cdd193e2ff495385ab183e36a42c383d318ee175466f81fb03ca2d441d08c8b06521202038c13f00e200ec898414187420212038c1410c620c7c19384170ed20a0c09f87890f0e04845fe8c0117ea162c35885d507a2161c2d78c0304d601c4891913310e501c65fe85bd0b722fc46028071211e54943668ae884d71d443ab8c0517f633cc5f94141864e09ac5fa83d1062a2ff42db86a70cea18c420b8769050604fc16682c70ea61b1c5ad8ae90ac207eca92806b211e0ca46028141180515865748675059a0b1c0ff918d16b6079c386426b80ca09aa1cccde910ea1922193c34b212632ac6668327000632fc3f48c08864f0d2c2f38ccd064e162c1cc8cf10f121e142ea86a10d2e078435185eb03160a0c61f805120410e662f38ccd0ac20e643578c8e8ac30c7c2f38ccd064e1e243c3812110aa16d42c385af0d66158440b8819191115862f080732a4a0a0c439856119121d5c64848558bc201cca9283270b160a0c42a881710e61acc2f74855863e0a0c3c487870242206466985d50b0e16bc4454819a5ce04fc6418c8919220cb41298c48865304fc12983288d0b1d3c59e86848bcf33341a585e70fd300ec032839d2131179e666834b0b6e0c9c352858b0506179c5fa818b0bde21c434f87e918de17ac64147e983ca100a2f5c13f0a1a14442ee889700e2433c13c8fb71f3e0e6425d45e7999a0d2c2db83270d4a162c3188283027e21fc64a87e917ce20646018855102e21cc86585eb0bce1d3c3a886e91809215618a85b7050604fc8348141000230147f7885517e11fa6141818b219621cc40b8b948ea707840f2918d17e10d2e0018cbe864f000c65f813f20320c9c66e92a7183e03241a58bfc864f0c7c3c4878702420c9c2ea85870b5633aa357cfad2ac10fc68348f8307e10c9e09083270bce36a42d58fad073a230a2f3c13f0302062c5f8834b873a44b2193c5e7069604fc1938ce7254e471c61180c918010c9e141813f219621cc40b83270d5e00a40178bff22a63082357c58f05064352193c283027e48dc19380252565179e0018283027e0b3416381211942328c2d58da9258a31bc0fd85e703ca3fac55a8051073a2fd21a5c31f050604fc3c485130a1a141c090834b1b0a432c95385ab184636a4806802f18f6361c6778bc3258633b21a5c8710d3e21cc40b831f050604fc3c485130a1a141c090834b19ce4a9c2d58c231b5240340178c7b19de418462d835919a60cb48348bf6869721cc40b858f050604fc2db86ad06962b6c1cc839d0d5e16ac3de8d8d079e00a419546af827e33445ff832d22762d121a5c873102e163c18f8283027e0b343c382c102420d2c2ec922303b6454c8468bfe869721c434f834b063e04fc1668787058214341638511024246342ee889700e236a491181471f5a3e7c0ed8753073203d425d434b859a0b1c0fd8283027e32040f28403156a0e746044329982e4f4a193c7890f06547a02bc06300fd000e4df832700061da409f87890f0e04841a580570b4a172c8128587001e45d419482cd0582076c0638c451cde2d248578c0886531e243c186bb0cd1015e655813f06520f441e9805719ba4a9c60f405799560ca41e9813f131e0d2c65583290fd216ec1e886af0d460c9c14188c3127e06042038c8d18f2015c40280891e861d4467446af80061da43de894719b90ca61a580030ed20d04141813f0d5e1ef44a48cdd12821ad45d6832907792526357834b128f1fa44a0c789059a0b1c3c286970d3a175c0fc493f8b760a0c09f8c3d0e1a175c0c58be91862201404491af188631046168751224e220a3f4c327027e39bc3f4818b06522fc23f4c181064d1abe00186cd00061da42d5834b064e04fc3578c8102fe3204193818117fa0c9c09f81811916022402287e918951c3661d8181185d1abe3c38e6f2516268c2038c4486970d2c678463380be09aa1a5c00319561da4202863306961c343de8cdd0d562f2c001876919560d04319840506960a0c38687bd19ba1aac5d883bd07a63084357806315bd1ef63c48783242d0d2e001876919560d043198405050604fc3c487870a0e1e0c2888121127e4a9c2d586710696488c4c389a3077a0f4c60a8045011212221a5ccab027e4a9c2d58949064e0a0c1a583d30316060460a8be718260114044803b0bb6251c612814f184e08cc3de434b9956101409f92a700061da44a4858f06820a0c5d583bd12820cac40b834a9293033460f49418b5604fc9538033005e30340228c14869710142e08283027e208c1a5804d22a124fe0018769195618cc361488587a6268a319c4050f121e1c09085a50c66161c4d183d107a62522319c5a5080a1e243c185d10c6619a438686af859a0b1c0fd86ae8e1b0f443538bca8d5f31e435781e516b9) (ReplayFast.packedGroup 6 0x146c28c89aa95d70bec7f487ad0a7a53ea574c0b7292927062b885830e120c744e091bf21fa53ec256848695cf149c55a4ae58a4a2ad2571c42911f92b7e292848895b70a741884ad98a4a0fea2c5c4350b151ef614787bc95a7146447b4acb8c1a0a9a55ac785279d2736174865d0f29272e3069288938b107491449c38cba4bb24e0c021001e039a4bfc2ed12fd26fe1479148932f1dac243425785be095a4c6c021002e09ec850497f85a625f6a34948892f73ba41eb8dce84af0894147825692f323dc491857f0ae2003c18e801d015e19c4469922f0c8a22cc77a8ddd10a60f4c2a6497785ae4dfa40dc41b10d519fe7f692de82bb05747b2431385da3a2a0aecb9112fe0c74655800318d600d42cc831f197e0b043c282cb0af2008400b858302ba08cc12a831306c213748a68743102a206c40f8cf7114a223c3df86cf110604d43758c610e3203f413b83b7190205ec604431391e20c7c65f831d1956005c00783671b5e45bc672415d82ba0c4c26e89c112ed0c4e3c2897d12f615e42c18743286e25e20aec00318d6047418e8cab0b320c7c65f87850afe15e41898021002e160c64a898d06c213748a68743102a3f0467b869f114a171436788831006318407e827704be320402e815d2046078433f86a119e126363c189c113321b944cb497f863a32ac2cc800318d60c7c65f8785002e003c191874f091213ac26f89bf138245344cf898d12ee205c4398c952ab21dbc4bf8ce50532412c0c480851811270618f8cbf063a005c00780811b5d26fe3a7800318d60b04165823304aa1dbc14f90c319ca30240c48fc493670c841918cf50a2926a621489b2934f10d42a5498f81d203fc08b895b816603424a3cfdb0a891da605b8d908b6b25042da87688bc7148c3c185e28ed31da44a387690a4644ba4a4c5390abd1da64a487690a7241aa3b4c7850ed1252648a86a7129215fc2bc8697125223f42158fe2929315fc2bc86970ae2252433484431326261c4cf867719e21da24a4c7690afe15e434b89490886264c4c38dc9133d25264ad89a3136625244db495b8afe15e434b89151b9227344d789498c7633aa4a3c7830ed1250635388f0927f24fc4d3864512c124fe31d863d12b5230e0c381791d4122ae29b84b8911b0bdc80845978b2e2b2a445c1c1257121d60e085508ec7071443a46a78d4e1d8a443c1bf1ba521d61eb895a90ab540c45948198fce170a3f4c53d0a291ef616f93d48ec70c7418f87628ed30c84191870c8ea7109c47e46878a424972310c6211f1d0f461e8831f06420c8c34385e50aa615641b18cbf0a291a1e34383d1063e336c1b28cbe8d0f0c7c190831d06461a1c386c55b0aaa14521e8c31f063a0f4420b8687063a154c2ac8cab1ec91ae61b48d6c8d630e049e246a786c218ca342c2e1296518ce00b800f010117ae16f91628bcf221c35c45e58aba154c2ac8ccd1ec9178e29d8f648b6b0c7c00b800f063a11241dd83b90c2201fa1e8c5b50ab60f422dac31d1dd116c60e1895a8b1710a44d1456189aa13244e0440989aa1022219c561134610cc4d945618836109c4d344099352106c4da43d1863a32ac2aa8f64875f111499743ab8ed61c221ccc037267509ce13990e68697188c31381fe865315ac2ba866c864f16442f742838c364eec455426b9ade061c69641e785ba18f428d878e827f0f4c94c407189064854242404586c641dc9f0400380e2011464381e7027e000ca2285b10a0e144419442538e5e12da022c26b027e000ca2280450496094c6248283027e000c1d48086850704145f9426b83ce336a022c13f0006079c64a85b1008a141c288848483cf04fc001944505820b2c65c8071199a000c0f38789063a1e1c2d8901d19e2000c6c481e70bb633dc141813f00065114125804925020e947e183cf04d645540dd868519ea33ac2c6839884d7000c6c481e70ba201c42f141e780e2000c6c4813f22aa367c0f38cc30b960eac3b78fc31cd618720f3c1e700e204fc00191551b3e332ca22824b19921b3c6398233050616340c08751064e437a0f3c13f0006511412580031b12174c2e685d900e204fc8aa82831b3e32b46648c731986331c2c6929080e3000c09f834b00e20eb40434071875e000c6c4807103ce176c1e880031b12079c2ed85d30bb201c41418c6d190a427c64741e780e20ebc2f080031b1204fca2282830a1a14447e681e704d6102457d8add08e70d4425b44099b36324c66b426b83ce04fc0019445075e17840388fcd1b120a0c28685111912324c1e885dd096e2ee45ea8331083e2f3a0f3c071075e000c6c484090ac2079c2048071075e000c2d8812108e5079e66d848d04d6079a239c4731b520f422b0c5d707a110261d7807119b6324c09f8003288a17847e68417050614342838add06622bac2af8af308362c02038c34b000616c409f85070a2201c2135c34b00060e5c87f41e78cea0ebc2f0834b04d6000c6c4813f288a177c2048561254e162c65d8755092631540888675059a0b1c0ff8c352642079c13b8fcd16bd162e248848f18be309c0608da08ac332d42478f42881310142048cbb186a124c61c4473996e33bc2478cd287a3060463643af8696000c09f85b10a0e14441e883ad075e01c60448070875f0d2c00183d1075e322a1e8c5e50697033c09f826b17fe)) (q (ReplayFast.packedGroup 6 0x33c4640817b1fa50c8e28387830afe15c4191866b19d62c7449f43238c420ed42d8850d0a0e0464486831f06420c8c222860d120a044425c85612a324b52310c4170b621a9c00187830f0a25644cc899f0c421b0463581c119d5188608c890d0a5e34544c945b18b62220449788eb0b621e0c2bf8571063e0c74310866b088a18cc57888f08c4323ac1e785b10a0e0c7c190831d0802257457a83cf000600bc18e86211946318c64f86a50382258422289588c43000c017831f0c4225e465b8c650d4a16dc33446218b2a000c66f8c670d5246740e0862092f3005c2dd859500061acc3348979230a05dc0c58b6f17dd25e6001802900662fbca678c4692bb000c017831f063a32d46738c691942337435681870b8200d42ce8367230923ae2d888eb005e15fc3c185710ce22204362892f858214341638785023215e42b8831f07620c443b784ef0c3651dc0889522920b003c00e80aa91d715fc3c185710ce224fc67548819b4e311428685b1082e130c28387830f0a04644868881137626dc4ae852f0a36151442d8f512a7a1b7c0ae4881805e102c67845e3863a141c2f145b18a0e0c7419085b1110122163e0878e910300bc18f8783023224342bf8571001e0c7400e867101561d8c65a8ce719423314610840511091d8e007801d0156000c3c1831d110210a473b8c990ec6306a440c9b7134619144ae44338afe1e0c2b886710a0e10cc49f8cc48e430b34582461786da0e1c6a543d1aa5a39da0b9c3d1121905760ae89b2805f00bc48681730a42185c22386870cbe0c742f1c3210b6350ac1fd417382e623da2acc18502f2061c69c417382e600bc48685b5001e00742ac8553015216c4491857f0ae219c44698645014230847b245b19eca0b04166842f800607520b9c02f0bc62432017c675125e26bc5c88ad32a5223ac5838b91063e2414782831d1dd233344d7852f125e185c3518675001e00740f08ad30152229c2a582ad05e2216442d8f4f1ea21e7c440802f05c64e7c2178f270d762be479288f10b1e12841de81731d3d10be6e7831d12f616c2017c31f1e0a171418e8ee9003a003c0548dcf005e2b4c2bf85710ce225e4793842f09921c844bd878d1355220617b85710042003c2c182e1035e4e7c0ea82cf048a53cc0a74409898622042044b91925e162a5afc4350876260a5adc2a1271d1ae677486b91e09254e3198952935f185c0b8892f135e2d6c20d89ba96b72d6c30b8171125e26bc28c89050cea152c42c885b112620bc4dd83c708222d7c36686310182496a5afc6750c2e05c449789af13760f1c5ad85190a9621644498411120a0c7435d8f2712f6524400e929e96b7185c0b88aed8a5a26ea4dfc2df137d241630b817112522bb448d8675125e105c56988a70a5e152c42c8f4f0f3e218438582f1063e0c8c47289050a7e03ec2604b538382368a5a4ce830302399a5a2c52f0f3d2bb630b86bd168a51f430b8417125e05c433a8aed2a5224a25a2cb451692130c491892f15da185c35f841702e219d4494852f114e152c156885910b63d3c7a8879f0f1a1c2ca6b4b49925e2d1430b81710cea2d225a8c2f1114d2d265768417125223ac4bc88a705c20bc493e88e4968b185c35e947c960f185c0b8857f0af21a82571c54308952ad618f831d138d24be30b892f156a185c0b889290a5e2b8c33a8321063a248c28d88a70a960ab442d8f510f1e18c49ef4ab58c2e0c7c18e86bf088a23c431989c780f235544e38d60935307047c446698b1e00d40c391848c2f2c1c4869393135219a49c9861709862c1c4868ab50a4a2ad42938978960f4e4c5838616938f0d9c6bd49678a5a151a49fc93f138e259c31f89aa967b0c8418e9564963b003c190831d003a029c2004ae5a04e1f6444546698c2e17949c9857f0af21a6c572801d001e02a408d81af060a1e142bf85710042003c2c182e103b60754167866927b253cc98e814e96134c541884b078ab22ad2582c00303ad055e86f901502ad2be618f831d1dd23c141b38f2495ef0ab491a4af586c218cc578cb071839185e30b8ae595ca4e4a30bc5b5089e185a4a0c003059a0b040eb46178b6a24342bc8571063e0c749c9875312820eec1dc8617033a26347634aef884e554a3a9c171060e2ad428b950b0e5a15047f4872b0042005ca748b970e16045c0598675122a241447287530a561324077854710b24f9c47e4ae785a64dfa4e0c2df15b510ce190831d082e0fe421949a982e2263621f89a8930f10fc57c4953863e0c744a9924f06ce25ae1ba8d4c92a70c7c18e8ed70d623bf249cc2e9295524be84d9256925b106c2a54171aa9e05c2141c3070e5505c64e0817112724b5c105896a82e315042bc8571063e008400b800f063a00747f492d7237e02f40b890fd03e653a449682e127aa26343538283077e24f44b88987016e3432496c92f125a082c4a9492f8422081c49749c1aa1615c400b800f003a270417082df02a22b9c57780bd15ea1cb45784af58c2246fc82390fc95e325042a18ae71ff213ba577c2950d22057c7b64ae793820b7c007857105c2054415f82fb0af22b9c150860f27f64914348811503fd2b9e00b857915d61a447d489c105be15c4170800f02a20c3c00b800f0342067c3088080938352cc9ea947715d61a4414d8ae7002e007405e89c095db) (ReplayFast.packedGroup 6 0xf5c0568c2a8bcb173c0ef8cdb192a141c2888065033a430c82d848883bf188467b850d058e0b2c28884c303be32ac2f28c610976124c80b8c81051a09845c1837d06fe33948058c088bcb077c3108cf70bca467c67245e5800631ac65585b90eaa0df47ff90ed10e5077e31081df0bba173c67285e50c660e246048669807a4012319c62103be17742e786690bcb33dc67287551902130c28682c70596144463084bb051a124c1308b8d020217943b841df8986188467b800318d61434288863319ca16440ef928510e21a7c33c8c610976418480b8c808cf3188431981df0cd319a4604800318d633dc6728591250a21cc3ed8027026a08cc082928f18a119a603790c083bf188467b863319ca1d542dc84c3192a14342888389070630246668065203649fc12e835d19e233ac62284bb1b9a077c4388c810d3e07ac02a81588c671e243c385a3204a3eda310c5d90c4243ac60446219fba318464a8cf30206336a30ccfad1901179623f8c508b6b1e1c3c293a68b17003c09187890f0e0dc41b28ce5195617442d185868813000c635836b06e20d946668ce51956463c93f8c2b026633aa200c5d30f0e1e147ba874d091a0d341b8843919c90c860bb800318d606140bc8c092ace32020eeccab19d6000c63582cd0a260b042838c2b03ba10040e28b28863b10a47a241ef88b6136c2404173801e076c0eb808f1f650126024915522ee45720a8c61d0b9a04dc30c401d9cda39da00bc00f29624c3a007c017121a16d42f28017121a054420b800f06420c7400e88fd0856107c47b8f970d0e029c32f891482a323c40b980178a86005c08d408398c2125c67b402f8d4a4ab2010d43510b1005e01780170a823fa200bc021002e04644c6890c804324a401080830b16102484d891b03de05422c5c017122a00842c586210cf225d4a7081508c43005c08c802f089e3ca22c5c01702322434017844f1fca07bc4da41518232243421f953b1252129c46c4021802e162c01088fd122a04644868151002e263449495531fb61fda2f1c6672851162e01780b08aff0bd42c54021804200bc38593110afd160e1478fca8aff04644868409087e554c42c8f4f11b224a42bcc52f2435102600b891480431c2c3a78017005e4c4401085791229008604181af005e40e417b82e102322434a57840900421e0c1674579843a232a2b8c43f094f0bcc76840218042003c2c182311ece4b34333902e82e30bec9ec40af85ee3df200bc08305c202bc5ad808305c24e3c00b800f00fe15e404182e1015e49f40f78fa9023224340b88571053a053c253857f0ede4eaa2bfc6a71396082c4b844a7802e003c03f8951126e24ccaac89430bc615fc253893c8bc713944e541ef81060b8493e802f0af20bdc0d79485268102be08c890d02e2020c0178017001e02bc2f1891b081224a426a852f0a92216442d8f4f1ea223f48fa88d9295e01fc4918083005e52bc40988cb11be01dc1478bf303dd178e08c953b121916c629789a68b2b251c8ed4409923654ec49484d50c862392057c93901070464486808305c610240b88fe715a6234c49480af1236135432188e5042251dc46540afa9c2020e041841702322434057892311a624540f38d15116614bc42989292aa61d4c48d40af823224340b8942b0106105c494852f11a6248c28d854b10b63d44057922f0c622cf447b458b851e46622bfcab51279129e3b786a688670a84915440991a6085c48a43af8c1a1de218fc2e3290502be7a880af1245057617d87ac8157146c8fe81e6810702ac041832128563fea0a8c52f15d902be3c782dd11a502ae4788119121a10ec319831f063a1ae2041c119121a02bc5af80af063e005c007831d0812054477f8ee502ba020c055415d863a10240a88ee5063e3bfc1d780af005e15e42c1815d033a0a8414a8d6715d61d141b4899f28423d0a0aec40902a23b02055cd6706d202aa0a8c57f0ae2003c338815d0866218c0a8415d823215fc2b8866d0ce20ebc2c5860f015e23c4353815d0042003c190819d053613bc0738527094e5012219c57f0ae219b42bc867105c6162ca3b80af002e10cc7d48633033d162e05783af0afe15c433888f10d4e0b8c2bc861b0ede4e3a1d7c57f0ae2162c1d7866c8b171024057831f063a3bfc7728f2106ce02ae4c18959001e0074055903c881302bc01786310b161b0c4a984088b1718c401786c9015e15e42b8893f0c3218541718b5a881325644c1863f132502be2bf8571015e19b420494710afe15c4336893f1e4d02be1d7800f081215c4308814d1cee003c00e80af24ea373a2b0c59510fd10ce017857f0ae21b249cf82e30ce1102608c858b12190ebe01786ca82bb0464486857f0ae21e0c2d886a702ba0ebc21986710ac2178c310840919a1188608c890d02ba10cc3b145e38afe1e0c2b886710ec633122b0c57f0f0615c43388b5f12b226644c18645198910ce0ae85e2875f141c3c1857f0ae219ac92e843282bb1e0c0ae857f0ae219ac2838b1d0232113c0aec5b10d4e23c4017815d0b621e0c2bf8571075e19c4362432385e61a0c05b93c882bb16c435382cd058e00bc0108017001e007431083b50646057430881ff20e215820aec3230c420ed4334815d252e32520aec50d0a0e0572334c5b10d4e1586001802f063e31146048c6b197e))) (q (q (ReplayFast.packedGroup 6 0x19c640819318fe2b84a1b8adc80cf003c64a81df197e00c46728053027e1e243c3878500ce33c42e58085023a161c09b899a827f1d943b78cf7091e336a09bc48d0f0e1e143a19437132904762e5800318d61e242d1859f0c0a32ac5728cea810b003c0188ce500ce33c42e58053091a077c65f800318d61e243c3878512762b842c385890b4632ac35387e720fa097c38f874d19ed019e033867502a60b3416381fb1685019e007867502a600c467281df197e1e241668787058e1e140fd81e51a2625b45ac8677275e2d52029c03119ca077c65f8c9500a6019c67885c1010a209c3f580d322da3202069c50d0a223f5c26084b90ece1ba2042c563069a320402d8fd718c1019e0078053006233940ef8cbf192a000c63587890f0e143428885cb00ce24ec82c858719ea16242d18cab22e2314435388230ac632047eb9567098204dc37440678b961e243c28193033a320460485c900ba158c41387eb02b2078406786990d7e3332029c03119ca077c65f8c9515ae064c0ce8c811812172402e8563104e1fac0ac85c319e2033c1078ccd0d7e2eda018c1df197e0c5c64a800318d6047428687850a2216440188cdb06e2014c678806719ee12dc247875517762ee41ac8ad706920a6433b867d0e3a2e0a033cc95000631ac033817d031232044028c0880cf014c67881df197e00c466d8c9500ce1ba464081df197e014c678803119b60dc40018c6b0b224a42033c3710b76000c63585910e9e1d842f88cf510e621c43ed88a52582214485d8c5118c23114069827b00ce1f9407e8c81091a20149468c0880a7077c65f803119b60dc42dd8c95000631ac3c3850d0f0a14440298c810bae02147fe8279100a1d843a68c0919ea12340c4928d20da22da042c00f0f12077c65f803119b6014c64085d702460dc42f0850d0a2233dc25b848f0eaa2ee4a1d877080a70dc40018c6b0b2205f402e805319ee4a14836907880a701740018c6b02fa0dc42dd85910ba652043a790df02b621c412f88a5080100c60ef8cbf000631ac2c885e1192a1e1c3c2835900621d9c3748c8100a63024042836706da32ac666927f19d61acc09f8f7504be41f43f387db0c6504fe0018c6b19d6070416682c103ae32041638cf103f61b140f28b12810b325401887670dd232041ac800318d616440ef8cbf2902174c9488cf080a7325401887670dd232041ac81df197e16ec0018c6b0b22009c1ba94810ad6174c67890d7199a014c8c3928c80a7000c63587890f06208c41287db10ee21b419381bb0d461a943358cea80630d640ef8cbf0b76000c6358cf700623024013837500a631844418823104a1f6c43b886d042e0c9a029c1df197e00c46048375000631ac0138cf706b216ec2c885e1062e04743c18785010a3204029904b064e1c640ee86a304be04fc83e90a319d61f9c3f587130e1e1f6c2b48bc50c6e21b2029c37500a616ec438869f114a100c94690f1091a02dc8428c4483bb077c65f8375000631ac01385bb0b221e140ee83290e2e09dc9469009200d0ca68518713170d09de0dd85e10e321d3c1ba800318d6009c2dd8591062e04743c187170e224a3441188250fb621a443b81350c6e0c9c1198ceb0d463e920eec7830f0a2f1438a8b84827f000c63587890f0650740dd847522be32aa042c1df197e325413b800f06ea16ec0018c6b0b2217843c3808520960c9c38c86ad0d6633c487a8cea810b0dd40018c6b019230ac01385bb10e621c43ed88a510da4a340dd81c1091a033c675932727320fbc666403199ee0d6464a808500620644043403183be32fc640805d00c232541ac800318d616443c482cd058211e47f78cf1006232ac09f8ccd215630ac0ea81dd253200b435e83cf0fb20ca4813403180c2000c63585910bc211d467a871925861f9443980d30fb600c4628447983be32fc1b386691955021667b81df197e000c63582cd0582143416382cb0a2231842608497010a3204146888904c20d9c1b68cab199a49fc0eb8ceb03822c62042c1df197e32540c8806315ae02141b3803d19550d66001818718d5077e0018c6b03be0d64672817d0c310d660ef832102ee325428385110b9e416424485070a2249e424241df992a077c66d835908f233942e7905508ee49e46308c51033a03fc604447986b2077c66d862119ee32540018c6b0bc216442dc847918a200c43ed88730c92333423a87190d6e17b2324cc9503be336c1ac800318d6164423c8c5100621f6c43987dd10fa188467b86af19e219e41f48649185519e62dc800318d616442f087890f0611d438c85ed1b9a1a8c8928cea8c93000c6358591079e0f9c67581c50c9118ce01885e588ee3142018c00318d600c43c38783026a4b041198cf50eda40fa23cc35903be11dc66d435983be336c3108cf7195618cc2f28c090cf21a1c672847906b2318223cc0ff18a2000c635859d08f233d48a68f8325851a9e40b914c8d0f46449d946798bca30240678ccc8bcb18cc2f2867919c904fe0018c6b027e42ac615467980ca000c6359087215633c48b98c2a8c6732ac3108cf7000631ac3198ce50702302403290ab185643ac2ee8c81005a1f64060869f188a41840888c608c67000c6358cab0b3a00d40ef8cdb192a0b3416085cf0ede1794604837b199a49ec67581d711161f847e0832f079e) (ReplayFast.packedGroup 6 0x3400d80a691e739940c08e7891e30de48c248eb9cd206fc6d9430f9ee223c446388eb02460484187819e91e3084446748eb801a005403f88eb061e526a475c8eb024223c40668e77037e233a478c19d001a006c05385810ae6005404086110cd636ca475c00d002a0c3ca4d83b501012396092812705c20b3a46fc66705d2548246cc2a126d92226170800d024a048400d92b72a4121fe109821f12bd16f608c85bc8e67112499945bd91b6222443f800d003e239c39980e70506249428f93f10dbe138c29b891f05da116c169857b002a2384185822310123d449bd84f10a3a16f447992251f6d234e38f8866919702040d1488991b624044738123024e222449282ed0a66552caac880711c23d3c17f87a30e16523445bc219118d222600a801f29d243f4444889f843e2442444c01500364b5c05e47338246049c17f80fb0e660a32442c51f09d2157a43fc4e9003e0034073887e9103110c2af487f9102148c2b9800d0dee121443f84870a120cfc441c4490abd2206291853b0abe51f437b83e7090d21fe2c08573168e51f4174866c8b7b12dc25c870b01d240d20d2c123024234a40d288c682af16f40ab487d80f25342317c96312aa1b944b245058c9614143d885010a163e4c15f862e8a0b0aec1628f930a0a18ba23dc5b508f51cf639d873c883b107490147b38d221eca43dc5cf219921de0af8fca90e3340c67c8d110192363a436c0a11405214671b8e0f01fe35022b4c1ff0ad207e241fc7f72805209e44b80ae904b077c38885cb0771208e0ff94190c411fde00880070151104e29884250686104a3f5c43b0a991f9622a84888fbb13242a4427784ee1eba3d6c46301e612ea3ccc73b0e6a077a3b6d3a1001640123b1c2cf0daa1e5a3a9c49707191d36242928f09010e561ca87768e7b14f43d547298a4614dc2af947d0dee3d540f79205008e4a1a0bdc5390a461ebc13b87b0804f009c0bd80512546434a0e5c1cb03a20b3a393c7970a021ebc7b885868e4305fc2e1471d86da110441f90f084ef174c7c9862304ed1c660358fb88e23188c2ea81de8e1f14dc7d546fd8e9239843a1400f801e550a374c00f26511a9e00793468d4b003ca7b4699801e50ea078c00f01e11a1e00794d28cf3003ca6a4649801e4c3a319c00f28ad1886007934e8c33003c9a245f1801e450a2f2c00f2369170600786fc8b6b003c39e458b801e4b6a2c3c00f0e5115a6007928a8ac7003c87a450d801e488a283c00f25ed134600792ea897f003c97f4479801e1c9a204c00f24cd100e00792588803003c93243ab801e49ca1acc00f1e950d26007905e8653003c25f4327801e40a2190c00f20390b2e0078ff284f3003c3cc4277801e3f820efc00f0b0d008e007802283bb0664a834189833e186a0adcfb70aea0f3209bcfbf000e227a097c51b0a5e3a2c2a482ad2a2d047628d852f1109034e2e881952729021603090aa810721ec6618bfd06de32ca029c0030106014c6344083838206fc610406780060b3416081d510421c82029c1c3182100c60188ce5192a019c029832102ee000c63585070a2205e464085d120b21222033c05302ee00c46728c95000631ac04192790ba2019a041c00f03be32fc0188ce500a605dc64a85a3221233dc1908c51000631ac3c487870a1a144466d84b7091e020c4c485870ba232040bd8c09007a41740808c608107336c02981df197e000c635858b00cf05e46404053806233940ef8cbf192a1434288805300ce1d943b7813f096e336c08e837306ca3024655819d007a4172033c053006233940ef8cbf192a14343c2851100ce02140418cdb06e60dac6048ccd033a443c84a861d1616134422384b709962f82041cc9503be32fc0188ce501a6064c64085c90105034e0188ce5192a077c65f8053010a168c28687850a22442467b812f18c2130424b8afc810b000c63582cd05821e146558daf06c60d940ce8ccd19b6464c0eb8ceb03822aba033c053006233940ef8cbf192a143428880670b9a1ba42da8085190209ec2e484b90106056a033c053006233940ef8cbf192a14342888cf70b8a019c06984b7098232040418137025f4374604836f199a463c9dc408383be32fc02e80530062339464a800318d61e140ce8c091b5e009c1b785a308ee33347c08c51185606fc04187d90d3e05642e181e119e21afc34e4083800631ac3c38783258204bc67a82330755019e67b806700a600c467281df197e32540418c61023a336c0c4819d181236bc07f85e4831332540ef8cbf00623394029806719ee020c08e8cdb058e0b2c57d8715158a0a342e8815ba4f204da08ecc6119ee0b1c16583730b163024640828d033a0984562408380ce014c0188ce503be32fc64a8fd71902020c57d871520fa1f9c3ed811d19b60dcc2048c08823b014c0188ce503be32fc64a811d026f413c6d7411d800604746354083806233940ef8cbf192a000c63582cd05820b2c0ce8c091b5e0dcc1b785a319b6333423a84771f0233d4628825b1856075411a81bf162d019e029803119ca077c65f8c95000631ac24680671902021467b848f0e3e020c66d907d033a1f9c6d787db023b11d423b8cf525823142042c7870f0a17343a1408383be32fc02983430e262bca033c48d1fae31fc0414053806233940ef8cbf192a1e14029848d027e)) (q (ReplayFast.packedGroup 6 0x240a4c4c15b00120cfa4c1c30502f525ce267898092cf25cc2248913043e259a4c0c2ed12f525f615791de92f70c6c18b85330e26475c9064979844a0a1a4bac1f5051925ce273829e92e31b7c3c78631260125b629a8317063219dca2049698a76220a4b3c11911d1259633b842b2791258ea19867723f12206290888092c3503447a495f8a7e4812479c2df203d009e13080269187104427a8546848b230c47941c9839209124aec621022d25660d782bd0456075c7b780410045255e4a184f506452556170948292a70c6418d87ba92a313cc27887130931253e306844507852536291879a929707d4047935e928b0bd4971924702be0b24385941303f5250e17984290d06229a2d8c65f1f0d14a628c85b0824b0bec1718529024924fe249848f1c69179e2f388b0926338d471d848f1c71239e2c881870bd9003600688e691b7003446d4125801a0492128c00d04a109de006827688f7003423d4711801a1c423ccc00d0f312096006882482f700340bd4173801a05ca00bc00d002d003e006800e925f003499246a5801a1a9234cc00d0d3103c600680f08d0f00343434679801a19e22edc00d0bb5192600686488c6700343194621801a18822f2c00d0bc9161600685848b6b00342da458b801a162a2c3c00d0b0d1436006850c8a0f003428344d1801a134225fc00d097d11e60068478881300342044403801a100a200c00d08010eae00683aa86b300341ac4349801a0d22194c00d065122560068894859700341654279801a09e20efc00d03bd008e00680229257016483f4925a59205fc0c28de4838b34240e28d7c923f14dc27192e0923714bc48849178dca3a22441c51f1105245628d831c922310fc68a490d88b6136c25d49098606048a480c13d25d923e644b953291db1b2c31186cc8d4f050c35348e7817602e401180f12989239630788e1834e00ec0d040db8456036a46fc56b067d236e29386f728fa195432587970ee20af42fb902d03bd235610d9452919f14ec970489d8a361b9444e88129107139c44148c7849645fa45bc00b000e03f2454c5332a8d228e48d9370837b14940de41cb8006072a019c033065d1ac61bc86b084fb0b0c13e47218a3e24aa028c0510e41227e01c81f28e1f136c38747ad8a7e1eb2444c2e1273d1ece18287b28b070bd42c141ef8a3e07ba330c5290cc10fce16283f290ef194c983472b873a421a317c00318d5162e977858a84df0bf413745db8bb64cf2283c2fd0a0d17c60c091688b83167ca6545bd80064ec22c2c2930b8116062cf91f0848b000c122457b85d222a21f9c2cd0be109de29e87990f5d094617182fb024b09dc7f4412185f61caa00ad3050a91003648a800d002a2354444820f1221005648a81212a420ba400a88e68243003448a88e702420834092897282471e0ca5c41218cba0052006c9150b0215ec091800d015e09443c288890d2d003647389150612048400a82e9138600321c6c305059d05e60bc81871d510bae17489c284a30bdc4724125843e083c4b4405385a6228a00dc7131bbd0036006801b00a60fcc46f80a880a70494090805307e60ba40ea4053824a048417181d500a5069607d94e4824f01e41c6401f852221da00ac91f05ae069448b8015124a0bb400f897d1201007e00a892505da049c48f82d709b60c2c4038f4f003e03eca72870b0f4614d447c401f834a0054492891f122e0b5c176830b100e3d3c47091eb11f100562c2890112622384175891b024e14e43c2891f034a245c16b85810af6005400d84db0a3e116c28a83cd0b7a244400f88ed1f6e135c2f484b70e1618ba00fc00d003e0cc4912955d04a2039a2dec53925c1161624681270a7206942bd8585060e227c2b987af0e9223e446a80150036243405e80b71be115ce29c9244824f247c0d289170af615cc2c281271212146c26a8f7f124a1e142de89012a92216c1838f511026236c37488ce8b7b247c0d28917121213547bf89250b7a24c447045bd923e069448b890909aa146c4bb880f10a624ba0d2c89f116e0c240d2811b09da112414fc53b20d506960d283090246003400a812111da020403c811b0b7a0a7c9c088c6916f183c45b41a5801a00540d2860d0c1e23b404088c700f635220d2c00d002a0694a4d807e927b0b5c7ac878c92773e34aa4493789aa190a49ac4cf0e2e1d62499cd771ca603fc70f493185fe048c09380fb218924be2a4852d11f124ae29b84db0abd24a63b391be9247111c3664915922a233e10988ce92371e141838f70922b014c473490d802a006c8df827b26b52416214896691fb14d4a0d48a39e92522243fc4ad09dd1df67db92628c5f0c2c451875a87e721fc4c0821712ad014e17c8052861f119c1f941bd888a4c6a029c30f037a00c42b987830a261604006801b014e014c335935d2a2506f647e85730b0a0c3c3c181bd0e1218bc67a41bd861e243415081bd120a24aa0dec30f11fa16f448682a1052e24143be87830f0a0484498894d129e251449a82db0a36088c1788be518d606f40e0880127f9243618782c1062123f618782c115b60c3c16093bf061e0b04188830f11fa0c3c482c123024232040bc8c6a91fb0a3c4a589350b0a1e142bd8745129e1c5467b430f824a049c18782e3059d23de1d483b3090d0c3e467830f11ee04840e18b5291ef) (q (ReplayFast.packedGroup 6 0xe3e128851b0a5e152c42d8f510bd6289c16d878f0c623fdc52d84d300f20f3c3c686e30b2623fc42e87d310be20ac4fc863712f619d434086c5100617843078fc1071e277c01993f292f727e4297854b10b23d3c5a8879f14761c2c877821113bd25ce22283310d962486347932292332a1c490891891df146c5428a8311de10fc4b8cf8d2aa525b6a13823712cf0cc4277952e92870a6c9784921928646fc3858921150a289c44ec4d51139258e2a08fe90d12024c0dc90fd0f7a4c9a37ed3310df9248616f8a1127aa0a6c4904961a6d253bc3a582309287250c508495787664fa24a1c20b13be1a1410389f892332a1c48c8a888f83146c54288ef09aa1f02477c8ef150924ee16d9156924f10fc54149218416277a47ac8f50a5e2a2248cc51b1422250c53a491385f22702485c42912ad240e4b8878c91f7059c01148f592222a0a477c813144d23a632f8ff691c7135428d884891bb14344ac48d7a45a1e8a464c683083647da0bdc2e902f5213627492e081b306bca5791cd0cea02cc20e406d81b201b2424c7c1102509f606c888d04fa01b603680fc8af7149c2bd4427884e19dca944847884e3452422c29b273d206e16b91dd1e924dfa1afc5d906bd1eae2a089848f2714f415d87b124d609da393c53d08b6149c3c187931f261c0415d827724d21ec2165c52705961e4a1afcf9f06be01ac87e46dd8d321dcc300945d03bd0b0e3c191ab259e0b9c37c85030a02195432587270b0e0b0c36e87ab0d1a100a3bfd47d09be236c32a864b0e7b1cbc39281de8a0b06d4078449b851e4fb220ac33d01cd0f56344850484a30f54128890a872b14fc2048116863318343bc86871fed094612884d50992246448183190506249a18cc8fb04a2132448184d51232130c22d926f11c60bc429f852f09a623bc1ea831908520c8c46b841510b23d3c44987a30f4a0e543858675016612dc08d8f8526e9105612884c91206116c26a891909a623bc26189150a52248437b896086371a3439e431790a610a42a643158a5a206a128c8fb07aa242c18a851b1242146447a825108520c5c4748fe71226126c4b6431787aa242c21483150a36248428c88f504a221342a6891310ca196c3e39429294a237218ac315062e0c6c65e8ca919b20e4c477807911910c6e1ea890b04a214bc4b34251924e09441ea811a84a30944481853d07aa242c18b83190636244c9228fe911f6235c33a852d085202dc20a849b906e153218dc3d5121610fc2a6885911260c6c87e80b311f60e5618b83190a5a103a18dc25112060c5c8df84ad096a3c2a128c9730a56126c07480ef11c60bfc49d88e904a224843bf851b108e24643968297124e0c6c3859199072a0b6c46e431b8a560c6c18b94fd108a3e2c15a9240872b23a414b851b0a92146c3bf831506360c5c18c885910b6217c27f8f5110561e3436f839529fe23ba1cac315062e13ac65783951935211e12889210a3614ac18d83170a921f5c42c88dd108621242bf42518a4e538448c8847124e15041284847862e211c4a88f8b10ba25ea49dc3d52715213621389628faf146c49d8812893725cc18b831b0a56126c7c5885d0a9a21343eb80cf02112616293825092f7146428d897a93031504092497b91ea24847f394e11226246457788fa92e70f54485496f8d2252ba4b3c78106360c648a348498e1653f2423c847056a25ea422c31b062e2112423c78106360c5c18c85330e26211a1eac11907aa23a2414c70b29c912661e481de88474eb430a43d5843e259c1ea899506360c5c18c89910846130c26d898b130226748df857301622614385896f0cea14c424c80b710921052211c96707aa268c4c843d5932a135c29d8973132a1d3c1ea8425084626ac26d88290bd22662414c425139220a44de44238846244a1eac53b132626841ea896711ea01e4223899e9343147c20b855e932725cc21284db0a7625cc4ca83d5134226944c089929343136c2ae853b12ce0c5c4d084671e0a36ac1ab8fb90baa173c03586c3022e0b1c1f049a1862a3ba24ccc55d134d25ce4ca896709ae01e44cc899500f20f544d08967062a0c5c26d89b112e626e48df91fb1dbe358419e93e8935701e44b38998921b14dc48649a7862a0c5c7828ee921223c92211c42312c5264e4c98307135926564ca84e9123120a62988307105126564ca89a38a760f5497088f48e531ca437b874c93330c5418b8998933f0c5418b899e932714c441449638a6a0c5c18c896290530c6c18b8319099a264c41488931086103c9c2849a933f358c77d91071dc10f5610f83d51225266e1ab8fb90ad6001c19f48d1867e07ba1eac3d50a72491410688d687ab0f544ca91ff042623424cccd771dde441c78548c9862a0c5c65e899b19510f5628f83d512ce0c6c18b8319119224843bf851d133223bc49388fb099a01e429a890308b649bc4718977127a201c36f84ff090232f44cdd107180d26664b388ef09ae24624c6c5d904b9232629d851f07aa0f3c4b38315062e3bbc785855f1f8604dc8838fad2756068c464495380f2358a1eac3d5131a249a1eac51f132a14e43c283cf12ce0c5418b80b112a61a2476f855d08ce3c1428a83cd012200246e5906507aa3c4a4a9d04d237d21164a98844932b087c4894993862a0c5c03c838a931b13a426d891912e6) (ReplayFast.packedGroup 6 0xe8e57c83d12a160b8493e82a1053a14fc17c83a30bfa438c08b80f917ca43cc8a887710df62f0a2fec3c3288a0cd419b8bc3205e529a1d1c53f0eca181c2fe8bab096e12ec1d18111294d0f46a8581210d3a0a8404383d110ee254e56b853f167e1eb45af81110132029443843d1aa160a840438b3305c249f40b7829d12a60f444c394452346265a5d7c78715fa25024c3d50b05420b8493e816f130e021c5d7895297cf503c43b869897cb07cc25a8f5e8acf35242b38eca97c353945eed19f096d2f6e9ee832097ab1e3c16d8a2a979f06bc170920b1f0d2f2e8a881d4978b15ac89e4827a376209a4a9c9d909a6254a5e1d1d103b12f0608894e4977f1fdc8554bbb80be43825dcc6cb11da1a824d5c9ab1a3203246ca4bb79aee030c6fd49ab81860304684432185ee0b8481c888d13563de47bb9083064126ae17b81af280640e400989aa9763385c6b180ff1c952ebe03b8bad9a6a06046b246dba78642ba2d5c1db0b5607520bfce9f02fe35b2288c5110db60b3a5d5c4610db62e569b481de8e7b1cf4a739368972318343624b8d87120df46a64b8788b6137c89c4b85885210fc5cf4b83877200f41e04b7d8a7a49125bac65f10ee1b142fb81de8bbf0d442ef4b6f806e40ca5b5c5d90b9a0f025b0c0e324492b4e3838ad296bf116c25b806f20cd2ae610f820d04322ae25acc35104a52d5632189d496a7083450a440f8a5a0f1c20d840e968f116c26f926e9687029404c4b3f89be539456bc4df0e5e2b5a484c1af12112cf6020902e813302640518022966b4a9484581b303b50e363c281af07192cc639a8785166208c49b48798966315ac2b7856d046240022cec5c70b3a009a572cb3115ca415a599c43f0876403a598c5770afa415a594c62921b12c7695287b09633087c1068b68962f39bc582481d846215dc40e4979852625e2587c50322f92c1e16492f4960b08941464afd8cca194c0ef40998132008a57dc0c70182373a57cc43f085210d45e54241800609021d2c3b3074a012a091c327024525ae92786b112d63b5a57bcf0b073a35da57ac0ff1ad92bc62fe860703bd2576181895c95df3b2c71e81031a912bb623084ba95d710fc2148bda95cb08c49b44ae182b6145256eceb31a920da475d4adb87ba21c256bc45b0d321cf4569c33b15fd02661938098958b10ec214843517552abe2608aaf09752ad607f8e18955f1394543cfad23763df2526c01908c6474a4e5c065229d27260d781d493872dac4858bdc937b2cfc4858b74936b476c38a91e48c6f0c9c167457b8c7215eca49899c8af726e431c899d05c615ec4da94770c6d26ee13a8fa68af715ec31c49b98c7253844ce49b78e1643ba4daca83087e2a1451d8a8923b63f6caa9415d8b0e1a340ae49b381fe38424d7c4d10d91267631c811b135e47fc4ce8a4c9363110c19884e7077526be541821f14991b561748b4680db01b40fc42eb9ed60bac2d782e90cb63dbc02081af10460c0c8bf812325b21b54268887703bd1bd637a8723816246fc39186488cc7146453446518cc619440ef467b8a5a02dc33d841c935b2e8c5d08b7c93573de411849a393462cd246ac8d50b0d269e4d38b61042e2c3a4d3c20f040e2cc218ecf8d063900160028802934b146c2a58f8d245d268e59987151631268654292d11511266653480a113f118e631c8a8692ef183c3b949498886139c98046398c7226744a4463992ee19d44a4838f0c72266416b8a8911fa29d24bbc949071e25dc10f8a83088e39aa3e4c6eb111e1f224cfc7871fa126662b9899892ef18e44a4838f133e15cc10c897705ae29d45448a8513be14d440d941b297a28ea4bbc2190ae629a453a8a8913be147429a82ed0c1e25dc40388091e9e3d443d2946d29bd25de4bb954b14761614513499f9292266610f8a828c7326644a4425184a218e2401c251100521a612888688f9309443e447b584a21ed2002c25100091ede12887b6933b084c4fc4999841a28424a4c94914992656170865f111206bc4a786c90d9a075c34781990b4a186a4c9d537215526462f4875a93170404798497b8b3e0b8444481af207202bc32781930ba24cdc0ef878704e525ce27693e292cb0b8493e494f8bd60bdc170865f035e16c44aa94630d99252608c838e924f10744b28839055a530a411c3030cbe0b940d792ef22ee4cc44a080a509a24d8c41149198a76213247fc521088613b44a4482d8c761474984882d10623d3c4588af7241d23ee0668d9491eb0ee42ec932291df15746bb483b8aba3bba3e0c33109d6253a371c2ef10cd164e340879f0b8a10321c7c38f0235162e172858b0272193c976438f871e2a0224dd4cd107647d21c7ca8712320e3c96b849b150623bc9f6829b0b25126e96b849b0d0a18de5418593843a277a24dd2d7150629d4296891113f10e3e48c8a87071e126c49385930bd606bc170851b05f22a2453a8a83144e14bc33b8f4705b6455c9568b5110b229a43188a3b1e9e3dbc4a082971ee6028c05282cf0e1603c411588fb0511164e47a89f8871f2464543838f0937146c5448a850a5e13543e08643093628ea1c7ca89071e10a421a843b178e2ebc30684eb12e50e3e28d852f0a96216c7a885eb05f2289c53a82db0f1e18c42c989f9071e475453445938bd60b844aa927d28ca28ec362867516a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b8c02f807d0ee240bc1d641c9aa160b849db816d0222015417c877128f6039ca8582e1276e053c91c816f02ea1844a5086cb248618c420b95110392135454d852f138626f42a582db2555072626e893282eb150c562844b064105b602a950b05c20be4188853f029e48e40b793dd022e03e40ba949702da07248579151010e074c11683b50766076c122820b0b23135450b41dbaa222aec26a81da8393542c0b7814f0a8617f40e4844a83a71e0c4e6924325061bc411f85f90dd10726170923905f20c449ee94970a7e045c07c816d0bfa26ac0e481d31576135426e8bb683a726ac9d58077124a1b047df918f1ac234ec6988d7d10ea35520bad50b05f214fc08b80f927ba0154170814f03764edc4c6861129421b2c0ba839d07520ecc03e859119b633943179165195505d630882f90a7e045c9ee82e11356074c0e681a30a223e640ba84dd096d2636a85854305c20be4188814f158a112c365819d06411d2e26984d516ad0d3e26a8a9a84e3257c4c68bc084031ce43a0827080ab542c17082f90622053c2a1844f15f23ca4190805528f60444871902f0401015629f8117045a37dc07c938d006e06740c8819701023c9474f8e7706c20152190c5fd289e51ec817420182ee06740c8819715f207967948e4f1b9e3c9474f8e77235a16dc0f2929483e7513c831940483b72d544f4414f82de542c17081f328f60c848178201029e172c89b9498829f542c0b781f328f60c84100869d05c20444817853f0e9626fc1a786bd03b640cc0d9814f0ad61a821a7c69d1772174c1a7474baa160b840b781f328f640bc088832104021a7429f874b17a60d3c35e81db064e01ac93143d18a5a480a1a7c69d069e2ee2100c2f90a7e0b847fc87af0e6a1cec10094970a1a1a24819814517cd0c86a8581f305f251ec3a582e1062240bc190805f032e0eb619381d4864307cca3d950b205e0b8417c8111062214fc3a5816f064246fca6394f326d21a841a7c5d524c50c8617094770ba62f4c59a8735172a1a24186c60503bd09de2e4834e83e7542c17081f32112172c13b89bf1ff251dc35081b307a109de0f985cb211205bca8582e10a860c3435f82770d4206cc0eb81db0642518417c83a392820b845844321aa160b840eb819b0bf909de17082fb27aa1a2413b860526fa0a9a186c94105c21a74100869b05f62f6c0d98311262a2f920f9d3dd02de542c190820107462f4c1d6808717c24e340f986bd076607648b384bc83e70b849c78087061a14fc08b81f3007a13741dc43ad82de0c84a858201075a2fa635e85fc875b542c17c853f022e03e43b8816f0642150c170938f054e0e8c10089410d9a4c5422581b3064e1a840a185d503b2010c26e83be8747542c0b7832104020b842a1853d05f64f543d7868d0d1209dc15387350a1a1b34996844a84030b8434e878505f60c4410082a703664f1a190c16f2a160b849c783a31f222f6c19086bd0c4619645f38bd317c2531ca8582e1271e0c849db853f05f21dc408b94f301f208b401b81cd01020b3c28884b7075a33346728c451902446c6554be785f609da1d1d50b0a860b849db938f17ca2e54a6382e10a7e0be43b8811729e603e41d18003027618da5cac2fb0d122e5413b4be585c21a74227853d05f61ebc43891f316612f8639585d517712f6e170869d05f60c44100819717852f4e7ba85d320e52f0e0d99356972b3ebc14e4afb85ea267a47dcfd92a1d17f6a5380cf018e3462116cafb11f617f2100c69d254a08020b3c167045a0b3a0b0c1af0c3e0584268822f0131261e0b4898696eb13545e9400b801604ec40e472f835e0b8439748dd911a48cc04c422d845a05a446e4b6f82ce2232138c27117291fa63c287e896b7167ca2c4af38a7a4de255dcaf31616242c55d4b59812a492259ed18d2752498a572d23f13cd2b56214843b15a92abe6f680c31a81265e2a6925501a1261e3a08288824f134c09348f9a006069a241c45b090623e40404827904e285a4a9c5d9290d120e01e8039090523e603080652409209e50c881314091cf639c81de8b2314fc2c8467982ea12e22c8c0f3064e53bc28884b681b703d406d43a38346440c7d44321832e2dbc0ec405580aa16447f7429d827a068a0b7d50b05c204840b781af0bd60bdc444948524fa14fc288829d0ece0e8c81c888d0642177e08b868f235d0e8e0888aae853b0b840d7927d0bd60bdc288853f290a0a742ef811107462abc47486790e5f3e1c59e81d68bbf14fc17b888d11f2045a1d1c111104e12e214ec2e1035e17ac17b85110a7e04845ed8111155e12e439793411eee4b1c39e81d70016053a129c2e116b505be26f816f29c2542a0b7d50b05c24e3c0b7950b053a094c22d860d05c249f4090853f05f21dc45ac83a30bbd1dc600c800b0e960e522efc9410d8a1a84572856d0e79094ea85829d02de0b8493e854304a618042fb876505c214fc17c8bab17c1094e150829d05c204842ef85770ad6116c3b8844b04a62dd23b8c6cb04a7175429f82528bbf2ee4225865f0d8a1a842b681b303b6075c052814e87a3518c0ed43a38c9e19e434c877082df542c170938f2a160b8493e81210a860a840b783a30d3a113c2288877281e2f9c56b876b0bbd0e8ea8581210d3a0e8c43b83d10542116c9128953113e2cfa2fecafb1bed) (ReplayFast.packedGroup 6 0x47d43164245885a0f4429682451fd2216433a853c87a310b41e8834e8a7b224c127442d89aa29ea0e9c1d31a91106e29e83cc87e3542ca70862f0c3e0fc4216841b0c9d0fc6317861f07e254c43a5851905e6229c34184d30c9f13545d9461f886a187c1f880450c5a18bc2a1861f008a02b42a688591e9e47d422586378be2373a30fc62f0a86011422580ad0c3e373a25bc679096d17e62fc86ca8c5f10d4a8594e1008a0fc4a8585190c5e14bc2a5885b105e18dc507861f28e6496a31bc5190a5e152c42c8f4f008a02b48fa85f1040e2cbc26a84dd1bad18be50d862d840e280a30fc0a113d517c605089f68a7b18b416743f1aa1614f44c241278876049a005c00700150f4617988c8848b1464496405b80b60fc20f9c1f3048908061068200849f106c1e84241849e09020aec57502b9177e1728b068b3314b4423459585ea23ca1d6c2f1075915ee022857a872f0e5c883456180be42ba288c1af2399007e17e801e8067166401944c18b1e23c225dc62310490fc62e4911487db0df42f843ad81de234a1d1c37d07e1005628d801486b30f541ac401585ae00521acc2e707460d6428187950caa100c3cc934c874f0b5c53843a385ce0d643cb432989aa5542190ca152866286a13ac27514a90a3617387030f2909d65198a5104e71354126c52f0b2909161008b4d042e2c32100c20f040e2c8a0f9c21f041a084c58941dd834245840d34167835e059a0edd4eb2805072626e906682ff173c25b4175a9ce18da0b7c2e1276d05b67e192e503ad009e2e38026808b542c0b7804502ea05b40bf82010cbe25042d880a305ee06bc170882301760b3c4ac9496831b250498a417faa1601140b6817511120bdc0d7816f05c214fc0bf81110e5e19640c681c90a1a13441a880af2672498a0e4c99f26620a9a0c6c1752a160114444816d0a7e05fc08882e105ee02642a1844b158a07ca0bfc2f72072177c446416d82ea542c022888905ee06bc0b782e125b205fc2d894b502da07245d789950c4214fc1ef83ed27fd05fea8582e1008a222414d9477035e0bdc288817525b205bc29f818d01720444397864f0a1a0f343c382cf0a2a05fc58781dd098106361708889207222340c8818d17d24bb20bad50b02de01140ba81db04020b844448245049a09cc13a80ae84e706bc0b48baf04e509d617081af048a2bec7fc89bf21363ddc384940e849b150ca85816f008a05d40ed8201048a044429f888905ee06bc1708a8708a22ccc9318ccd04e90916088909b11120bdc0d782e1054e0e8c2de86530cca075495a822f844e1882100c88905ee40e444685d7235e4faa0edc1752a16011444481af02de0b8430f9477296a0a6c0e482e1035e0bdc288853f0222188411781db098212ec0eec4dd150d076e19480af1ec24f5a0e4c29b05c206bca5a861f05ee40e444688dd0bae06341178bc303bd05d6a85804505c20bdc0ba809903922be42a1844f022207ca04cc1af278602620e4c543089e17f20bac543089e542c022888905c205d405c81c9253e065c4e441c9808a542c2a1844f02ea044457c81f282ff0a6c0d782e10db2539c8f989c90b56063419480ae82eb0b84a3b82f711120a6c81c888d0bae06440c6887117861a5c29e91f302e902660d786db179501563448be6808b026402a950b008a438c04382f90a7e076a022c0552a160b8417c83110ee20804a3d82452a160b8417c8055013207243b88201022251ec32f8941062214fc59e824d08b609c444883cb017a01ac931828d0d921b340bf85d303ba10a493c8044851b1494146424daa160b8417c8055013207243b88201022251ec32f8941062214fc1e78ad508b6149444883cb017a01ac931824d051b0f6c1ef81d9118e4694244424d8d921b346b6944f1e0a43e40ee8ee906d20932022c0cf1a7635846be8d31008a3552126cf271cee26a477441c9aa160b8417c831100aa14fc04c816f0ee20804a3d811103920916a07941f049a039a0e4c5430c3a2cf42288b331e4a35b40bf845b15460724118c6b31e4d080629f8117135603e45a141db822e227ca0f41d3936638f20b6c65f25e5026602a950b05c20be43b893b702da0264a3d81cd81ce507a0e4cccd289e0f9488c40998a7e045c07c8099296a523c052807d059a2b6c44841758f5e2cc43d8416daa160b84a3b805502de14fc17c8311276e05b40ba865f12821b1436486050bf606645d58f6303b105d6a85854300aa0b849db82f90ee214fc2288b3302ea0444a3d80e70062386472788910796008c02f8af482eb0154a85854308a20be43b8853f022e03e404c80a5045905b617093b705f21dc429f947702da1a745e994c70cbe08c44a0948f26d20b3c35081b10baa1024931416d85c20be43b8853f28ee1ebc39a873b1f5e539c5988afd26d2523c5f393e90c0a0a720a7cd770192375a034d04124c101560e4816d02220154a8582e105f20c440a7816f02ea01a487181d3039205b4a85816f029e0154088817500d226fc91d836105f248e417081cd28f640bc0ed93c100ee1b041d38d7d1afe34242b08d54839b1b2c36485f90a1a4cc40e694ac80d30b8417c8311292e1dc4a3d902f00d21b14a2f903280d31964904820103aa0b241938069051905d60e4808702e907260b680552a160b8417c8311029e07240ce81970d96)) (q (ReplayFast.packedGroup 6 0x8446148dcf1bae23148ac8d0900f227641d889dd1bb20f1c2c9925b09fe115c128440d8a320f44a7089fe87a30b8c29784c90a9221743e1871316ce1d6215ac435092a146429784c90a9221647a791e110b6224c12680ad0a520f44337840d134a27f415a89f6881b12b450043d1892a0934056840d09920f4493e8297057a0afc2508a010422516c4f344a1a4fa0b4414b85190a86047431886db0cea1a3c345864f0e161b721e8c6a30a5e132428c854910b23d3c17c83d105be0a3c2508a011532084443089e70cea492c35044a1844a03dc28c852f0a9221647a789a513fe1c4c430812f0cea1b7c90c943101c6188492f802287a3078429784c90a32152442c8f4f10ba1f0c3e9885b1ea2210c1e8886b014208445178a9915ca1c4c350829502be1d64a8080e91b4a1b9c9de84a111511036264840d0a3214bc2a488591e9e47d430f440d8a5e27ac4358a18849b10d424a852f099214642a288591e9e4784449885b0dd209342538651081a28fa328c1af05c22beca7186510cea218454982b514f5194681c80af0e5e05a432844a7892a0934374852f099214642a2885911263d3c42d8703094e0ad450747038a5e13242a288591e9e28549d294e115251ba621a84950a5e132428c854510b23d3c8f0824d0dd21c0c521852f0a32151442c8f4f23c2224c42d82f90e1228fc520863b0bd61da2381c519147e129c50346e98a5e125426485190a8a21644498f4f10b6093417c80950a861ba44df8703052e1d2c3188769152a0ad453e47699ea214bc28c8bd5056a24ec512474b937e06bc17082f912823e1c39781d7059e1fdc8f985110082454413e80e7089e2142381c9bf0a5e132428c854510b23d3c17094770e062a5439dc21d13cd1c0e2978709145a24ec549424d886a524c24a852f099214642a288591e9e478417082f9012a150c381824d14861c24520895513aa026403b8d6d299235da384c1af241a21841568675023a07fc318872e849b14bc26485190a8a21647a791e1049a2554503820b13a9093642c8f4f23c214641268a408e070b8437481af15f609bc32c850d09a205a4057426f835e0b844a0872f04de4e3a374c9650a5e125426485190a8a216c7a888591e9e0b844df9477104e4e9410589e48d2f1b7c90c920701ba4fcc4e84495812a15ec05689990c721254a7087471342377a24ac4351b9e18e41719477092a34248ac8dd729c61a0e26a8a84892b01dc4ef440d94720ad63c083c70cee3dcc907840d092a0ad43dd46378dbe24d22f8cba10e262dfa294ca43134a27ba139d47d04c7236c32a864b08f109363218a07274a28ea101c2630405025604a950a848b1f8c0734095812a09345368045042e27d204ac095049a10a45334095812a09141268b7d14e618dc02282870a5e152c42d8f5113ea28dc5a8867504e6538453842738c6e150c16e86e8812b09145be8095049a29ca04ac0950a5e0934a888529137e09ca294c52910b63d4453785f114e109ce5378273146d14a62a5854d0a362dd218ac52724e21c9a126c24d0a520c5457c4339867201f430583be8a5301142948543049a14fc08d898504eb02b42a1844f0cde12b413a4529849a0c565be8244849f087c4fe424daa9e093c57c8315049e150c126811b048a53842948217152d14a628c852910b23d3c10882170a5e2a4c4f182730d0628fa126c315049e150c08d94e1008a280c02282450a3214a442c8f4f13fa14bc207821d049a273c341c0fb0d4112b6050853d1bb90c561278543008a02b418a80a127ed0c5602280ad0a8619bc22782759e4e373c7dd863b1401093e21a824f0efe093c18a8519012a09d2127c045015a0c5428c824f0d0612b4381885b0d2e152a381cf51245e02846db82a10de308444f344ad848a093c25685eb008a14642a1852f0a96216c7a889ef140227b45a882db0cea1ba63c786310db71b24362860d0895093e022824f0d2f14b42978a7e849f146412789a51532290c1398a9c849f280c207824e862b0c542a1811b012b1e0c29f8527012a48f43258a4c862b150c08d8245050e03ec02286971536135418a46978a3214bc2a5885910b63d3c34b89a50422279c350c29512890a1e14b927d057a0a1a34bc045137e0f42341ca5314aa14bc4d289f08cf31a3ca0a45f9814227ba0b3c68f0bf1000e0018166862b2a7453f83151405193e29789470f3d14f631f91e8812b0b8c3c1853f05f2116c43185271f261e5c28a864b079a025404b93dd23650916122853d141918de3bf95108c5f10fc42a81e68be348fc511457f8e1603ec2bf453d848a011410389f4848b10d412244ad808a280a207c4d513fd0fc62a6885b1ea248bc50c424587e209140228a0f13d6475450c4245881e0914a858121008a18b2207c90b008a187a1e8ca011ea227fc91f89ec849f1464126c9ff049a27ba122c0452a1602b429f824f07a23fa47fc86751f5e103c29e8244881f15347538859095a224c29683c703c610421e8c24f008a02b420783d10a7b02dc216440f808a153442c88930a7a02cc088861f081e0d044af453d808a12b42a688591e9e47d44368768895b17c46eb424f8a7e542c17c80450986153442c88930a7a3fa43d78675095a43f4059824f0c3d14f6261804509ba14f230fc20713ed14f605685430896153442c8f4f0c6e) (ReplayFast.packedGroup 6 0x151c9f38858838b0904431950b01ee09040e2828d85f627020e2c543012a0e3c00d81c5048228dc077951104ea21743e187d310b21fe42648a6f04a21c5ca8089db04d204242f0829b02a601cc0d34241838a03dc00d8095048226749b2828c84830a4c07b854104810a4e00d81c5012a150c1c7811b095a29bca88827510ba1f4c2648a3701de1cc4a8789db14ae0a849d1428d944628dc52480ef15ce098e4058f68849b0f5405891bf0d1a1cdc2da8403051907160e280f70a82006c1208a49049a095610f8a6c849b0f5405891bf0b6a1a3432a82ca8483261407b4005868a0d1c00241c5aa1603dc00d81c5051e0b7ca3b84a713b608444fa41c581ee1cb404a801b09fa18e207bc01b14e603dc12081c5003602544ce814b1712087c5bd414b899214bc178871f029613cc74541c584aa098c12081c50f0603dc17f82ef05ce0894981829304990bbe297801b149229b451182d3283619dc53342638482071400d8863149229bc4bf8a2284ab090407b801b012a2f345ce8663084e2f1a120c457038a03dca70801b14da1324537843f0e26153442c8f4f04810936a1487050c4e09540e58f5684833dcc53341c5aa22025400d80f70c7209d442d84c9048229c47a88a6d038a2922120c095003618e413a88591e9e478451b801b01ee025431c8a71003609d442d8f5110b23d3c2978a6d0af2079c1208297049a27d42c28a0c849b3d4400d8a6d03ce02542a189f5087e28343a5863114460b6c956424189fa0a3c9f68a0c838b0bb4a6f86a92421052e8f080ef049904ae26a884881ef006c04a80f70256198ca888a7310c6288ca52955912fe203c51b8a6f10a64b4c1318a570842299a095c0f7003602540958a6914e6132413a82ed06262194389871f0f8e29bc51b954b14461e8421a412b874e29a41778a7281ef006c04a80f70a2e13c43319511149229cc26482e329c2218ca49879714de288c4fa86df0e26556416c8a370eb251dc44c889b13b63d3c3fa812b11ad03de07b801b02965384524414b81ee006c0a589131491052e22b827510b63d4442c8f4f01ee132400d8543149229cc5388a2323c20b6c51b811d0f1a259414b86310dbe27d40a5870b168a19d436d414b815a1dd43b984eb0c1e052c52b808700f2071469840f78036115c1e8886307a2292413a88591e9e132417c82df14e629bc53891e10e264e940978a37141a1b7c112828f04ae095407b943101c6090427fc1b500450f4627e8a6f14920f4453944fd94de12b653887d71445115e04a801b14d106e6058868925ae46fc18387850da21b644e682cf03724c6422b44a785c24f5221ac2e70df24b3c14982250caa192c9a5847912ed098ea3e84eb04c50fc6078895c84eb14ac3ee406d860e01b2046c2e52605006ea85801b0a82025404689850c7214ac264827525ae146421a854710b2224c0588675094e081c1f844a793ee2ba44f544a1842e2c92049c6fd012606e422bd32721f909d621a827486034a9434d85d70b05053e04d898e80db01b487e408d811a542a0a2c0ef0dc5023600d87ab0af6132400d8541086a150c0a792d7089e02345cb88890ece3c7a046c2e10036053c1c68221012a4b5c0d7935503c215ec18384a1011a1bf48df408d8a32132421a852b0a8e21743e9885b1ea2216442187f910ca0c040a283c708ae2a645218a2f01de09449a9871723be09a407080df093e0acc04644a18a3215ec26484350a56151c42d89bf2916051439d885b1ea2527c24ac21d13a5115e295949f22ae28b450e82ad12f904e61708139051e442a0a7c2e10a3215ec26484350a56151c42e87d310b2224c00d8541012a3fa49ea91bf0cea1254059947b292a40bc22b86850ece438c0a74495a37e43f4074827b264e22dc08480a92769115e28c857b099210d4295854710ba1f4c42d8f510af61324180816f0f7a27741288a38860329f453d923f144905167a88a95145648fc549413982721e14172930303620c041129369028a050c2da80f126222c5c87e442f85ca06bc2179388881b1414981431f82722722177c4c90cfd027e14c815f11ca00348e6850528d5006ea85801b013d09460778730813f025404f80ad04a20be421a8a89140614ac4d28211153a0c7c4f442b5842e280a128c86d04a20b7c501821108ad09465448a9b1462280c3eb8211153a27a41719477148a1d1c38b8dde813f10d428c857b0a5613242a388591126094404f82b50bd62a5c50d867b14fd0ad654b8a311276538454e409f84a214642bd84c9086a14ac2a3885d0fa60b84206809f08ae01dc08480ef043a2e4a04fc519099210d4295854710ba1f4c42c88430ff2219454d82b51462291411180ef0e2e4d4c13491df2a1e127424f80df01c20acc177902b09fa02361aa809f016a0232206c2510819115e9db89e8881b0b8415a947713d10ad610e8a9684a314642bd84c9086a14ac2a3885d0fa60b8417c825112ca520c4f48077021203bc5224251a92614642bd84c9086a14ac2a3885d0fa62a6c12882b5148a03bc0b7873113d10ad62bd8a9b137e094654e87d71461093638f921c80370ad421a84950a3214bc264854910b23d3c8f0824d015a0be404a82510bf227bc10889d505c6520c3a3801b1481094605685190a5e13242a4885b105e21644498f4f05c61e04a3b840d0142))) (q (q (ReplayFast.packedGroup 6 0x21743e981b500e6021ca00810b1ff608dc06e829b11ed06d6264854d135654dca0181b5014e039402184890dbe216c195851b08f508fe24690db264e22dc05389aa812b3cec70f8f1f1ca6125c22880ff15ed01b6164822500d9013e4f389e313ba16644e7404baa16013c146950b0466024c02782df060614fc04a8525273e0d2c4df8243017202ec088838f044e021c31080e5051e0cf47ca87070de608fc12584d12106012c0ef83950d963ef48849262872b0c0c1ef83ef08d21b14166939c8487149429f830327d6090c07c808728060b340da8891072a039419e8f950e0e1bcc12584d1009607f41ef8fd70d950cae7a8832b2a7a27bc4ff864314050caea9f8a98809f013c04a832a809f013c195c8630c71013ea858233012611cc02780b901760e3c599834b010e08cc0498d6d0222089c727862101ca2ad2027c4730a7e0f3ca8582df0466024c181854327d6090c1a58031010e187459988911ada3c946fb83cb009e0e54012828f067a21fc25589c71dd23cb4782858f065617142fa44738466024c2a18473017202ec228838f89ba507c147838e88f72a5410b8a0088e7542c16f82330126150c228824388b60c0c9f580f301f214fc26e8243281e0a3c56990830de6077c2ed8472871f038c011434b85be2112180c1f91ef23ddc2ea83f285370d2ca0e428f88b63e82146c16f0c71006e1e7801a8487507c121940e825f0b7c09742579f3212da0dcc8f90d9505be7f381c4825f0a6c9ea4093812604bc5024139943628544f5891b143104bea85816f0126244c09c80f70272095c14681b90bc615ec0978a18851b13542648b62837306e44318a1884af218c1464139838a15042a18125051a0e3c29584c904ae0c0428d827510b2217442187d30f8615043c282df05f2285c1478139140d0c062a08125143104e6112813926d21c1c180847a851f149436e9353126a115406e86df062e145212bc543071e132412b428d808a164412bca190373285431789ea82df095c049950b140a150c0e2828d05be06e42a08fe90d1a46fc1838513071e1bf44b184a702de0a3c50c84c90a3609d442e87d3140e165612889d08a2701142ca42578126542c50280f71fce28642a18fe70e120e3c4898257025f146c13a885d0fa6132416f8a1b142e052c3898a07025e0894147869684af146c13a885d0fa6216c7a884c905be0be44f58a1b142e0b74a9e814b023a1b7c5038631044a095c28980dd037a21f450547099fce244c17c853f1432011416f851b13d6286c50b82dd09aa24dc08e8a070c620894292845b0a2614540de80308e07070c4cb45778aee512a229c53f1121024e0498453041e28aa37cc785262e06cc4b0445381261be4381857b038a542c84d874b099201142a091bf0e160d7c229870914591d2e33782748e13071432f84c90a8621743e1875b0bc21b3422284ef1e1628941a18a2088a70b849ea8fe90d0a23a491887670eca021c9098453278201e455f4705945e27b44888a2a8e07024c10389ec8df3024c518890b1449114e12984528cf710fc33d46e9834e238480246e3aa7a27b2287c1a111c253c218cc4e5063102ae4fb80ab14f90826549820913fd0c5e28783168dbb03bc38b849c862f14944b3848881270c5c8df950b0126011405885d3051a0b7c36e84a7051e1d2436b93b7037219d42a08785038a15ec2928515078a14ac105951504ea216444989dd0c5310a405b84108127024c0e24595a37e02c4344879905be150418387850dc5024e8df8541051a1e1405880930b2a4a94314889127a1024e8df80b10a820a3416f83070f0a1a244df80930f321b8e9c785251122116c383833b267e42a4244462b888a4c32049c5d3060e024a2cac3010c56165236ec307016246fc95285d303661bf2331c5f11359131e26386628a8b13142a246db90a620f4461457fa3ea1b72216c71314810c5eaa78863062e10b44858a4a885b295418bc9130db60c5c022842c862f0c5c31c442d885a47d445f885308521534103840e885b10b453e8a7b0a3624dcaa2857f14710c5e26486e323ea0c5c45f46e385e61b8c13a851b14f91b8e42c8f4f241a29ea36ec57914f11b6e0e286d914fe18b4022865f0c72132421480b7041627a49b9809b132e01cc03c89430c22299236cc20f152d144e28993f88d37240c50542c38e9e268c38b8b1a83730b0c0dc467f887e10a45ae467b88522dca337c51b145d198e3898e8a8ca310fc2148a788c4f2a7448a8a7e8c3f280c8f089ee8bf3241441b84128baf03a4a87458589a61faa2c1c6e50eb2226444d88431ea253e2294c67d0d0221a228cc3c9283912661fe8fcf06761262256c5050959145e15e91108a0b14145c6831e8a0b0ddc1c183851aa113f66b2950d06e2355a256d5411ac51216023833e884f109c5da8bde868b174c0ef431b916e19ca173c00701cd093629383448373093417380b106361a340dc42ef85de3eda22bc4cb23c510d622d87e886b3133c1ac4427899a133c5de4403899626421ffc3fd07fe0cf41e5802286b31c4c8f293a486370c6c1ac431588b60c521eac4db24090f4628f8484874f180432c86cc86270c4c1ab4347844a096a1a2c2e90f3650a4a1c431f9dc63c6c1bf8d6486271c64177c5d51f5a07f2165c2e5063d0a4e30081de837346fc0dc87488483) (ReplayFast.packedGroup 6 0x1bd4090402f815603540c08541035e0b8417d8785005e1a145cb80b1111253bc3b281f501324f044e9402f830202ac06a80450c7214ac0ae867b05c20e3411081e10cde152c42c885f10ba1fe441587d30f8607142648125145628b451281e5143a1c5c8ef950100ea0ab401741e5a9161252092c2e1071a2ddc5bc812527ea2db49a989350526037436f8b7106622b7a092d48b043a2b02090c2e1071a06bc9aa8785237e26ec44440d58412012c055815d01aa04844f68599144904860258a2a81ab012c51740ab8a8202ac09281c481571504119818103c205743c281c503ca04843968b971fea02c431c870b0cea192405582e1035e0e3444485ab27ea03543b094c081571944264854d10b63d4429580ab048a079c4f742458992153442c88430a5603bca12807483cb07140c085410466057417d878503ca0b842bd81af071a1324328854d10b63d44128851b05b61e343c786df0c623e1c05280a306124fd412294c0861308ac1f84251838a057432884c90a9a21743e187d310be20ac42c8843061214ac54c829314c61494198842d1486522c39d41e582ba11ec0f2865104a2100c2968a7a893f14ac184847b0fae24444ff442d926a4d4c2ab86df01ba1f92201c2511a2a27fa184ca950fae2a4a0c0c181041326040e2418182ba024c18481810af618e409081e5087e09441048a1683cb2a4c26a923f11661944a81418181260c2428d854103ca057426487d704ea216442e87f90fa6100c3968b970e1610b4317818113d6281c342859483030bec2a0872d172e1c2c7fa8145030227ba216ca15028a28fa201ca93041e285a184c15d152a083c50c418185c20602149c079277a17a43a9840284a325c491f41818a821be20aec16f04a2179430092d70e5a02c433a91bf0e1604842ed815d009618e41348293094e0b8432c83a712521d840d89445038a13244748f0b1e623bbc1b3818113b10a4e18481c50526283c2168a070852146c03a425182de4b5c04991bf0e1609442bd8545113a127a128d2d7012602c433a81c5097e197c2a3829b14f6285c13a80b710b213144498a6104a216422a3c4c90fae28640a48a7d0a9a02dc42c88930b22104c1e281bd14c512fe96b8093097e15164ff8207142d12fe3eb849f9432081c5004241899223ec120443b92ca0b8417b81af0b62197c292894f014a0fa44a09439059e4fd44378488875f137c150860f0ef61de483d86fb0d0e12fa1d6c3ad01de1ffc3ea950e816b111405a42418a5610ec2a240b58c1a13ac19888f5075d01d607784c90a56151c120885910ba02d403a4459889e114457e92fc86ab1a4c31988d50ee906c60eb81d90b6606c402183e901510a4e1058207139d09a696b872d1f5e179430085411fea02c434491bf0ba60a842e093fb034e238414989570ef21dec2d7858684a30f140de40758ff2210c3e98269093a127c128810908b201d41aa44c5898a17e22f8c33526450a4e36486cd0d120a4a282c50517521c5c5c042418a5609022f1c7fd0ffe1f1442593e48bb70d7c8df45c59436556450344b7896e28222dec3a70bc9093632e824c8b2701ac1dd45918a5a18a22abc4cf0db914663ce866288af14c422b4505891a17c20a1c4c30a09002e0a1800a8a271aec4bd415d8ad605720f2c233012505e60bc81e483b70b240ed416182c23e8a13ec11104f9140629a859289ff1e1c3b144f389e6070c2ab44f3910e39ea25bc4b7012511a62348a7e896f28444bf8a16895718cc0584473888a240a238ca03152e244454e446992fe29ea216ca19130228221ffca4329c228ca1fdd1e11e922b9a1d2c43f15290e562148a24871f08444f443218afe0c84507434b8e3e10b2195cf5103cf290c0f38a3e8603089497142df95e21dda055c651015629e2161c2190426273a14dc51b15310a3e1d583f323350a360b48b048317117c5b041818302062c75393951aed092e3898ac882f305e45a4424387e60eac268919a847f18ec4e2423b89d6503211bc3e10d99012e2a1811b009608cc2f58092845f3c7c72784911e0907c67da90cc836b0dbc783406d9aea348c24b8d58809f084c555404b838a012c24682330126013c96b8543023626fc3a3834b036a0444114818d00d906d624687470466024c2a184c9045206342778087176d06362228167075618ac4d7406d862601b20a6c4ff280505262148a7c809f08cc049804f0696542a036c48d0a8601b2068cf9b060207f2036c47109de394c78584971e75013ea85804b091a08cc049830305be01b408a804f1fd246fc0f886950df9013e16f823301260c0c03681110622013c0d7818d0b7a07541198093038a0294117404f90c60b7c1198093060601b408880bb01660c444df8227009e188204ac7130585013e32881c5009613240728227091a1d1c11980930a86153404a885f0f9a052404d80d100ee013a0a4c4ef067a14940728149074a0fec1ff85190be505260728303049608ec0a4896d210619aa036c2df0466024c1818311137e012c24681b50f0a15047f491bf21fa01b434a870b265603a445b938920a2053412d80dd0992041c29587d10fa6210c42e849d09e615220dac1c50466024c18182df062206d40d7818d0cca4cc42b441b590c608cc0498303137e012c11f81170a1214042858651099208cc04985430a9a)) (q (ReplayFast.packedGroup 6 0x149414b878d0dbe21644218f4f002a024c06a80b50626021c9bb89dd13b201e41a18d6081ab0354108821d13f903564e7862f13c5024e14b852f002a0bf40af90ef0d421c2c074827f168a127433a845503f61d340db84eb06921ba200dc63100350116002851b0066542c06f852f0a9221647a7801501261a8402280fb0c71024e002851b0066542c06f852f0a92216c7a8881305b60474318801b13fe08444f24045891a001428d80332a16037c297854910b63d4440982db023a18c442c801b13fe18bc549802f01ee00543c686df1e9e150c35080e9048204e4530401b805e03dc0518014800b00cca8580df000a006c00a8045013e43bc54a83a50e16153442c8f4f1ee629f2022c6f11401006e14b802f01ee005402281af05c2028c3328653029e2bec23c850704fa0a22002c0332a16037c54c81251402001431c852f002a03ec0a4854d042221644f38f4f0d41001654c801b093e1c4c500891d0d4600140a48a7d09ea1534049885910ba1b843738f4f1126210c3e188610a022544a808529068621cc10885ee800b1c4c16c852f0a92131c42c885b10be21741598f4f0fde20ac3e987c310c2528ca8085b70dc21b9c53e81490cfa14a43da887310f2205406a86470009049601780f70a5e00542bd814f111a02bc05986750292049453e414f835e0b8457d816915fa028a06fc02f153a0b6c0558a9b01be03865a3863881bf00bc54e851b01ee0054295827510b63d443c786310146280c238809f071d028e4a080a28157238c29680aa80670574019950b29c203840b7814f01be0606178852f1e9e476c3d28a930cee29ea0a7ca3f042e27ba070d4e10af6524c1a5820110b23d3c8f08b45147e19dc51c40df90b20802019d50b02de542c171815d0a5e149c3c18015029e00cc06f89fd150603ec100885904223d3c35089e281bf10fc10e809d8a9a21644498f4f0a5e005404e845b0a7e4f7407d851501661a841e2818113b90276a3b89de806753840e283cf05c6149c0de890f13fa2a4c16c87130402194453c885910b6217c42e80931e9e1fbc41587d30f861b7c37086e7241a2184a80879b0a520acc33e86810c6221cc40180d51f82001607080df046a00cc0e38211019202742f78005071506f6a7081bd042e27fa0dec43f0a9a21647a782e30e2608747b9947713b9053e00a814f0389060633b841082bb00bc0de94e102de060454d8a9702ba29142a6885d0f860ad401780f70af618dc7b541bd805e295410f8a97037a084c50141bd805e03dc1758014830300bc07b801502de2a5c15a814f8f06199c051c2fd035e0b847c382cf014a028c115862116de008a09cc1bd26b23fc418b412ba83e08e4a07412180f210a4381410b9aee43fc78540d590fa4fcc2f7409389aa1c4c3ac889911423d3c421885310c209d42a6840512a101d614a946a804306bc17e899f09a2000e0d782fd133e3df40b480030a1a075a00ac0d50042005417c802f01ee01d40498233141e286428d82db122a216c2928f510f1a1b7c0858a1109be1dc422d93f1082a2bfa085c0d5002a048403a80211432024c28d82db141e245442d8f510f1a1b7c3c7863110be20ac214802f05f203dc24684c90b8a0a5c05a8a0b00f20d0c085838a824301d40108a190a36024c16d8a0f122a216c7a8878d0dbe21647a78429005e286c06a801501ee150c34e8a15027219dc7b9944710ee1c2c5039145052e04842288f28824313ac16f40d580ea035450b802100ea024c0908a1880430054a7080210af601d400a816f142a085c4f5402180ea00540b780d5141e19fc2648a15142e00842a641258db622fc4304015805e03dc03a809301aa14bc09282d305da5294404880f1ea2214c0958a190a3600542a584c309a6105c34d412b80ea024c06a8125294a00bc4038f4f0642283c17682d301ee555425b8a1708020ca42108a0a824b01d450440d580ea0352085c32500f213242a6885d0fa6217c3e6802f01ee090408580dd15be509c284814e80eb024c119802f025603dc485812505f206040b780750986132426986390ee2079c22d8a59244a51343e04075824a06040b782f90256242c01780f705e6024c0f382050c7214fc22d84df19b649bc448825707923a9c59f8ad7022201d46fd81eb1e6d08160b781e7005e03dc2469559147229f414b851b05b6047405a92110c62296433a936b00f24e0a0f3ca7d024229ea0c0c1250256242c0f3820109aa0814a7081810a3615c453c4205921629ea100c6510a99079e42c8f4f0afd0496095890b005e03dc2978093024a079c2c282050986132426a899d149629ec16994a50efe20247a88a7d04022962102c02f0a92153428d8a4b14b20524aaa840108d229d2100c51b08e5049610084c902490806049812b0a5e242c100802f01ee15242a6851b087e2e145ec909b040a2cb2100c85910ca3d3c3e38579294a2e7a0facfbd0d8d079e42c88651e9e1f1c8fa94a51495079653094e114c506064858a7c8257024c0c0812b05f207942bd802f0c59079601787d7153618b40178955041627a20c0c02f01ee04ac0c08fe71539060601786d882bb00bc575412b805e083452a41258af60802090c51b0a5e04aa06ac02f143502ae0178a7e80eb224426f83c92162175482b402faa16060406a804500ea00bc2f5812080eb) (q (ReplayFast.packedGroup 6 0x7401285cb16b6003430a40258082049ca578121003a14440af802503a205944654025808207647e1813d024e52bc090801d05c206bc7b3851105fa00949e18080804b0b04594815f034e0a6408d81150172188407885172086036c06b846b2abd00760958511295e010409381bb027607640af8fc90b3e068c01c85a90b12169c3118bc5004a46ec0bb81e104be044402d801d028639c480387d90d3e3a540aa91c500b238fa0a1d15f21aa205434f8143204e399a0a1c1391cc6414c71441399c263c348b88e72803b007480387d90fc21a7c7e0813906c60de419783d31b8d04e609c8edb1c7e414c747413986da41f4749405b9cee401c3ec869f00b6050c83e81391d21050e7238efd20a63a5a09cd07d06ce3a7202dd15f1c823a4402d8ed6824b04940ec412b824e113206dc5d308ca036c3248742824f01040d794af0a22057c17e92d90d1602a4268899f05c22ca407b81110236045428b851f125d02a632c943e80831444a57804105c20b940e7815f29da068c0cf80a9024e0a642f0812b043e2a52095c12b043e2a4a095c00502560b0459486e5043e29b4545851d26f622bc3e1853b0a3e1d7428a84cf08b618e2095c21f1455049e14c85e10cea294c5278a49143e294428e863b086e179c40940a9a95e25bc02081cf05c2144404786750166057c817929f0086068c35f8611237602a40938a46815302a4176812714b24f2c52b41278d7210c42128a66815329fc5398a6508321ae2020c511011e06bc093802103ae010405440218cb20082093d4af0a22057c0d7808f0fee47cc817929f02e604ec092cfc90b3e068a090c1af25763dba08ec4d107e607fa083c59f1f9103de3c3878903bd039e21c91be81c3273c05089da81bf0c148de40dd8576456a06ac65f291d02d647581c103863672057c30515e61cfc4ba4045808a12845d240ab800a4d0a04ec4ad0286027418f837b1dd502761c3952681270014567404b955e031c0678d0e808b087c1098b38806700140b5402f800a2e2a00dc1e9000b012c0024015835e0b9421786a703a90016022852f0066006ca858005005e27b407b816f0cde28bc16e8015144e024c2a5885b10be3d444158a250dc61e3c36f8631013a28b41438ff7143a28845a884d3024219d420586c50bc2049a04ec2dd0f1e00bc07b8005126e135450e940f27ba28840598120812700141ca4015800a00cc4f6801b008a00540a58a1d0126027c10889d281270014a85801b02de28bc019866f04ea216c7a886e30dbe00bc07b8015008a289442c88431e9e27b416e84c9023a18c40a58a1d091a14bc2a18a2d0e2604e451084ef062601e41a184571ab203a4350808680670014a85801b002a15ec0178a3101ee052c32f80a31439006e022852f2a1600cc28d878b000a00540178a2b0e0a10fc2bd80f70992052c00d8a1c808b00140178a3080670014517803329c228b426a80050066538451682e3145610fc2938783005e28c429780150a9a21647a791db143a08744e986a102be04440fe9467013900ce0028a2b043e287a00dc14f015e19d410e864f136e274a002c1c5008a14bc019801b000a130c049851b05b613242bd8639015602d401884d30a4a116c52c891510b63d4429f878d11221b7c1e4874d167d02d62618015088a0cc4a0792530df61bb41218698815702ac26989f31222297a055c51b281e1b7c3288f9d0f19024e26180150992134c2bd863914c62804198941f281e037436f86fb0dda29f40498a95088a1344929828f0d31024e16c845b042a49bc1ff8223116a511a022c01b000a07140178a9d0992134c28d82db0c722994a0786df2a2e189a019c01b000a130c01984c90a5e15ec0e2840f05b2135414d8a9909a624445308a93088a079c18e89028037542ca70950b000a006c0b78033099215ec0e28683081e0b6426a84d314c2290411181810fe604aa019c02f069d006e00d950b05c61e0c00284c30a4e0714330868308b603ec29f851520ce0f243a0873c80371324002c01b0a5e00cc00280450a360b6c08e85490c62216c7a8878d0dbe024c2bd8639038a116c29280ab09be4fc457f874d2092011c0738019014e02d417888291d1502d627989ee815714bc022851b0a92216c0e282db1ea21e3436f8639281e15ec409885d0fa6047400a950b05ee27fc530950f03ce03a4a118120812700cc002801b008a146c16d852f0a92216c7a8878d0dbe204c42f882b10b23d3c08e8631002a542c17b802f091a478452080f70a4a024c30f832b1fee28e451a8313048204841a180e9016653fc08b8325038614242448ff11b95024e01780f70c62005417b81af05c2250416793f51472024c11d8a34812710a401780f70c6200547c380a5013606bc17081d705ee01e41a18997024e02cc359888d03b6058451f4045aa16290c0a5857b0c72280416c804502921532022c0451532137c11182f1005e03dc297885910b621747a787f50fa61e8c095870b03ca175ca724045805e03dc8ed89b5117e1b7c429940f0b0a298a00dc033000a542c00a802f148a2a7407b80ab05b62a6c00d857b0c72280c3178a97075e0e3a00dc51b005e03dc13a80ef10b621741208f510fa629943c692fb020d0016019804501c2542c002804505b600cc06f811d0036146c297854910b63d44246802f01ee) (ReplayFast.packedGroup 6 0x2be0578172825b14fc26e81c9281e254c4af40af8e9e00cc0a7813b015e0bc409680f10a6a1e8c13386e5003104b6019813b05b60062094c2e328e9043e0359120821b049410580da815f05cc09c8715029d005e0d782f705c204a40eb89c90386144c8f987f7280653b400b82cf103a156202dc185015e016a055c097059d024e05580928143093c05081688033006408d40ed8e3e51bc15781e48033065c431801b2926014c0b9813b00363f9c050801b1fce0b8c3c182f901da06ac0d682cf01b64fd4293923d0f2e13fc3258655236215a400c811523a503b6a39814905b20b8c0868211040e071c09280db025204b4a4292d70272053c38a80ed0f96149c91e87970c96195437786a509a217ec33c81630d9602cc0d1841728a104367f3814305b2088c3f687f1106603c4984820709ee13e406d880125ae0bc40a740ed85e21e041118f4f0ff22004433826509f6043408780ed0f4e1edc40c41ed859207b211ac2fd052a08d415e8310846b044414a92e281a307c406841b5846a08e40da82411ab1025604a89a2850b3ed47db40a18142050a13fc04711a109f6519871514a909d61278a48808f07bc0238f5484e717ec18642639d5a3ad41b48d4084af01e469f8d4306ca34f2128c20700a5093e050805281af081c06b424b9caa35ec07f8e22848b38dc6a081031d79090e27683c0848308e41b68d6e847308d40da838306d6356a0dac387070a06d211ac4fd2a1a0e241b98efc84570b941a3421584b608941544209927e3ae20f5c1eb12d61ac430b42058e2e092a101c77502a21dea0f5c96b03d60dec1b18d5a83d735441b78eda83d32e64271852308b61ca2012c52309b6116c3938315004a1fa20d9c539058a06bc0d98b1d2379079e38981e585da23020e9c6ff1ea906968c890fd1fba01bc80d931082ab14642828ba2821714cc38984cf0b05014e08581e51406055408c89f100a627e44bf89ff09d2055408c89f1049e055408581e5140604644f882ed034a2804aa5880d105620247a8853b0a3e157c20b805313f24b8422489f713ea02b44f9851d0686133403c838b29be0f5c6eb41a582aa14ec28f855f023227c408581e51406014c4fc897f13fe079c139844913de27cc26683ac80a7014c4f780fb02aa04644f8810b03ca280ca5288071e9e074a029c1a51402055408c89f10216079450184db08b607ac02981e883d70554291811913e2042c11981e5140603a43a686f713fe529438a826283d305540f281d3140506960858155023227c40f28a0305da552c4038f4f034a074e486870b243e14d44fb41a58216055408c89f103ca280c22d84db034a27fc93789ef04460bb4aa588091ea2201c3fc8f4f0a3e0b4c119878101d20444089874d0dbe4dec4fb84f109f247d4a0d82b913d619d40e941a582aa042c0f28a03023227c4176954b10123d444038f4f09b6204c278881b243e27bc38581a48217079450189f70a6a07a44f8810b05da05540f58a012626206c4f7830b100e3d3c910921f13f21c2c100c4db034907ae43189ec821705540f3853b110627dc0aa89ff03d627e44f984cd00f20d0c274810a83d705544ff81e703d227c40f28a0313da2e6450093130a7623344bc84e313de4b849bf89f5100e202428e8f4f11263d449bd94df0c8218d44fb8535078e107c90f85010e361f220f3c1e703d304640aa41e582aa04640f281e793fa087c4f841e582aa15cca8e41db85220c020e9c1ab056e080a0e8c11103a5073e07b8514838b27d431e8a7082bb27f429e8a6c81af082c0ae40af815e126c06b41c385c24dba0dec5a30b521b3202bc19100ad06de17e8741051900160028426834f001438e4199800a2c420cbc005151d061e0028bc8830b00145e84181800a13620b9c005147905be0028b8e82d700145404169800a2caa0b2c005166d05860028ab682bb00145544157800a2c0a0aac00513f5053e0028a908297001452e4149800a241a0a1c00514d504ee0028a28827300145464125800a2782090c0051601041e002844081e3001453b40db800a284a06bc00516c902be0028bd680b700145f1404180ce0f6c23640258f261894451401d89ce121a00bc187030a2ff2006c1bb02ee057c28894af0082049c090801d06c2009402d80d7002e00340ec81a3178a3f242d383b307520e742b7845901e23f242c48bc51f62169c31182bd03c2097c057863901b6041c092902702ae1f6440a84cf10764ae470491051cf9049675384911c5a457c7134107820e055c74c8e0b020238ba083c4cf1e15036e06d810702723b6a083d0270fb220540928491020e3812092ceeb257239e2083c49125d2390a06dce0d1c620404750400d803a035c28894af02be010409380250242003409e80f10a2e036c31040f1817203c200bd4af02be0104093801d0242003415e82fd16b6041c0ec819920760a1400b80fb2061035e28894af1652010409381210582057c00e802500b6188422780d70e19016e0af94af0082049c00e80250242003417082c10a222ca405c862101e2145c02d8125027a036c06b812b822a447408d405ba95e0104093812102be00740128511017203c428b85d3057a4b8c170819d032e07647e48fb10b5202bc47a84e70235009609d807d02490036288815f0532184c470800c803b0104a5781270a22))))) (q (q (q (ReplayFast.packedGroup 6 0x844591404f809e085c10f8aa0809f013c5684205840a2b1c38f8b0a868b197c287816307550d0e6ea828d1b810cf66af8d75051a354a199c03d067e15ac875432b838622aa194c92b04c2122a104c93104123adc24b8ec8841312441044321859201b218fc4cf0e610c763458262862f13b4440430da23e0c341e843158da20d12186c5d311290c2e10f8a788613147c93040718a3e01c20a6c309029a083c5594309829a2b42180c36121a906061b0818085fb0d841a6408d86fe0232179c38101190bbe1be808c85db10c404642eb884a0232173c4d701190b7e21e808c85bb0dec04642db86f2023216cc38501190b26266808c857b132c04642b986ea023215bc37301190ad61b8808c85670dbc04642af86da023214dc36b01190a4e1b4808c851f0d9c046428d86ca0232144c36301190a1e1c4808c850b0e1c046427987060232138c5e9011904867da812080030db4000423f8a3a08fa0d2c39b0349099607b892e84c703dc30c42598b461212009c01305cd08a64ce82790c71089e1bb808c83eb419c22d8bdc83db267491e8638839f1c9457641b5835e0b8417b82ce834f2d4c527418d8836145203cc079011905be209808c81eb03d4113411d823a33f20a6c219029905560aa8aa504262b320aac21104322c7a0a6c21d04162d320a4c249238104b65d8812d02020414690412d9c2e380c0818d1a813b02741e1808c82433e6c86681f8820f0d0c04640a785fa07ec0fe811103d9000608381a71082000495f4021835e196401080b90ad1028e32f80a2812b197c22291bf0b7a1b3430886030b6a0a9a024c3df08d5010e1818fb5050a0c4c12e9390807f406c0fa402fa1b64fbc08b4005851a00fc002853b0a820482002c02f07ca0fdc32b8005011a11140b383ab01ee50ba01fc02f07ca0fdc32b8005011a14fc222816700920632017c005011a111401780a71f3600fc04a806b111a54da01fc02f014e00140468445060600fc29d8043022e043c43d86c280870c0c021806f022244847d1403f805e029c01f812182920992053c02f000a02345be80a7088a18440aa811b0a4213841cc8121072e0fe41e5840902590486002808d09c21484222816f078630641f184ae814f0014046802f16fa0d4c2228897215e029c0a6816f006602bc1538d33024105be1a8853f0a4213843d683990786257419983e30962073a0a6c005011a00bc5be839f029a055608c8236829b14fc970811a814f0014046802f16fa12d40964095a2424f347cf403f8a820d7c3d9402f814e00fc0178005011a11140a6857302320aa4a0080838e8e020c0aa821904260254556414d814e00fc01982a725ae0992017c82305d606bc1538639270e1d1c079814d005e02bc71d80ef02dd05360028969011903ce1818111281500fe0538005011a03cc01f941e81e70c0c0da811101f203cc0a641b5811a14fc4ae846309ba12e2053c00525e60232024c0f729b1010e99388b7014d00161818361000a02ec02482890ae61484223811905520a942c581b51f721d1c1148259075612648559045008607ac2a7827284b31a3c2fd926c836b06d426d8288836b233c144414980660a92024c1b5000a02ec1b080491f7a3eb40ee8086809301240da800501760d84040803d0291095e6da80cd1d8906d60248005036a3524763836f1d7506d605d836123763ef4365411d819e03246d840839d8a033c6a34049888e00643c5800501760d8496b804904ca14fc0188111006642ac85c889107ba0f6ca138577290e1df2024c361006235240648db7022a0f7c1f488911f722b72002c08306c2012408c8fe725ae18e4189802f0e8e03c41b084ef06860014784404981060d84189830300920474152858b006614ec2238117264e22dc053900510e1047604183610606046c29d8447022e1db4025404986c2021c154804b088e13bc12b809307d20f9c02481d8810706d4138867906064fac07c836105de0a242b98447010643a404090ab007a00ec1fe865b07560a1c37982588107111c290867906064fac07c836105de03cc29f80830c0a047407b84610a2a0f2c011833d04c6493469e836f1d5506d60da82a5051b0464144d2d7046f02bc09c41b58066111c3904083888e06d40f58083094608da138c27105520a9c08c803284e30c0c9f5940b035e0afc1388447273e024a143c70f29ba011a138c361010e012a03dc07b0119099e1e081b5011909960178ed483d70ef40f5808c848303ec13893dc8473116c86441d78e4226720e3c65f1245070e28191ec8297341c2498cfa824f556c894811a811b0234531814b0232291c10f821314be47fc4f9408d811a291c08c814a811b071c0468a65029615cc0e1408d811a1e2c7ae81e50a6a2962046c1c7024e28d40a5808d06061c5453084e30e161e2c7ae8a5911fa19d410989f31efa3e8c7d694da824f1e2c7ae8a590a6a0794385814b040202360eb8a650472295c52c849b1416079c10f8a5f14b61e2c0468a2107f628d4093821913b102360d780310a661e2c7ae808d146a1c7c0f24239829614ec10f8a5f03ce075c5328a5b041a282c4118a2112fe213453041e78426014a0ebc14b038615cc0e3c20d1415070e10f8a5e835b14cc0f341ab8d6e3cf20c2cb4b067d05a629d888482933aec75983631d8d047618186790239) (ReplayFast.packedGroup 6 0x3c17c86bd003201ac00ac9550029016e11b826f00b601ae078814323aa014a02dc19728f20d4a027c00f088a1124027805b015e01a601f835e809f003c2248022807f0b84a3b810c8047036c086825304a100567c3872f06e100360068004801f112408d40058236008c02781af0a76003c0028015008600fc07d83d4807f008c043807704322674164803f14950056007821912d20052027c00f0422014a01fc10705d60c4c6ab855d1ab1003e4eb82c3001e00fc02791ff13cd00fe00780230126055c0d7824d0035003e092800f000a14ec5a3803f13ae013e10f89e2807f26742748883010e06a2007c78b007e26744eb811b043e008c00293dd017603ec29f800f0556261c26d9205121a097439c804f216a01a40f79443013a11244f1406987220cdc198902f0239013e28f80691ea9003e011800501f606dc9ee80b9017614fc28f84db240a03d412e800f0c420394930403f807e275a020c0e9021500fe08d821f0046278c16b803f035a279201fc57313d1008e1a8820d04322742002c03f000a046c2248023043e08644f140238236001401f8449002b275c10e8a4e800b046c01f80e3000a50f4390899d2742008c03f90af001200f402084ed00d6438c181806d009e06bc00a81f105462e0c10480d322563df2036c4ed0c1a2484399406b8e42001401190af22a250f49d0853b022e0aec162830303aa2a7a011c03f00460aa4276829e8047001402f803f004613b405280df029a06bc07940238e4226740718022800b00fc00284e100d60aa429b888480d706f42fe40058bfa00fc4ce806b055213b4073814d009e06bc08880d1019e0484002806d060607c2002c0cd019e00140a5412196d61d94866826681a300fc2fe806b05520344073c4ed0c1a1ccc087826681a300fc03582a909da0a8c4ce85fd01c605340d78111025a08f4181938901a232b409f826680d717f4071803f026201ac276818680d701ac4ce40e3807e0d3c0718305035e05540e1812101ce0aa40e840e781ce090a0e8c15502623b1a0e1c1550bfa00fc2708283055206f60988187822209120aac34f01c60c140d7803f272e4f0c9f790b5007a0c240718573007e0d3c0d7830526aa4e5c9f7803d02aa4f0c8a8856103b244d4273932282ab0a0c07384ed2645038e29c814d110600fa011c747004637bc0638ec480d71d1c0118ec480830aa44ce874704ae008e10282190a09001620b85fd011e00fc098804109ce0a8c1548005009e05340d7806b049203940718f4d205e008c1fa859280d7139c28f81c325b9001637f808f09ce0014306909d23de06f4a95400589ce1f0419883bb00d6023c00280bc8263033c6a440df8c1a1ccc4b98779074e23b418a40a5807e2a7c1b9804e807f029401f804180660a8a01fc041007e01e40438d4105da0bac0c340a5810e01042fe803f014a0aa408e808f213a0aa40e840a5810e01042fe803f00f213a405282a31a82350c16f82ed04f20a6c5368d451a7e17dc12e40a5810e01042fe803f0dfe0294a03811c814b1bfc11984e9008200fca8481d7008200fc03c8087059207dc6b182df05da037c0dd81548083021c01f80a50552010427482a30262074a0fbc2c9222e09ac44b8fd70eca0c820e9c99d03530b240b4c0791aed04c627495090dfe147c0e9845b170e09fc12c8247239e06c402781550d8a093c0d440df8e9e35cc696859b02621f7c3ed888f10e61bac2b286cf0bda35d43b28d6e814b01e49c14083a3221afc0fe4041889600fe08d8087007e013c0a681af0082187401882a90106047429d804304ce0c3c0f540838aba010401f80310c3a013c0a681af0a42021c29d804306c602e405d8083002a0c74a228360810702941ef81f70c4101060b4803f009e05340d780870a760c0c0218363017202ec10580a5002a0a8c2ae820300820c740a880df01050d8e181940b022d082e01f814d02d2013c0d780430a76021c05c80bb0c42082c00a82a30aba044410187b90082267418e815104110c761b1836506ce0da2105c03f029a18840b4804f0a7614841ef83ef128207de22f851481074764a2a8f7c807f00fc1a78087088e24641548721010500fe043844703ee0a8c08e865f128217f401f853b00f235041058d3e807f01ac01f420b85360a246a1830f1a7907de22381c71cd6172c0fb861b055216020fbc4471cd6071c2e580870bfa247c1d3899d063a07dc48f899d059201e404384470bfa04441ba80ef1586082c5a043759a3e1dbc691431d859201e433a820d043207dc55880ef02121f447a794110bca2af20fbc1f706390dce399897302ce1a2c34c41bd8d961b340e181bd0e221bcc1e840f3860603cc08b93970a7600cc151804a86e302b40d7883e86df35541468d6086db35ec1778d5486d735e41778d5286d30d8c1b28d4f051e35621b1c36306d20daa1b1c2b5051a0d8a1b5cd4b05de356a1b4c0c9011a0adc6dc436781920bcc6dd43659ba203246b743639aa203246de4361809e11341f381d8833333fc680828d1a0905866bb8d7b056a358206bc0d702c208440cc435f84a2036a1a9c053042204921a8c9d7041628221a7c04f0ae62a7a1a6c34d056a0a34778434d9e5e0a3c776420f96322d3c1078ba48697293c1a4c20f1411053655c814c868f35846c1848f1aed013e0278219043a)) (q (ReplayFast.packedGroup 6 0x14404c954d233e01ac2b58fb7013e00442c480a5004e3ccc72b8e8519d241342528f430b3a06fc07f8ddb1c4a012484e402780a205dc2c4860b0b3e16940ce801b0132467c03580270ad63edc04f80a500520cbc40a881f0d3e1efc88985c71e86413473d92c1026a386c11980128153171c19440a59a5e34946b88035209a3d0c49587e7102e0cba04fc08d1af9026604f8051002e06742d2858902ee34c401a888b0fc23f0404c832e813f030c013c051002e006c8c8860b013e02346fd86090c16005c00d80a5013e064c82a91910b4a16242ae84ef1bce37ac6f184a90382009c70040a5a322167c6ff409f80a2005c00d9191033a16942cf858902ee342c0548d1680a3005c00d91910b4606746aa80c31be5006e302801b00a206742d18d551dbe182c15b85a3002e20ec028c0a500a2182c04f8293011a3c2a04fc19d0b4a167c2c48177013e34ac6ae80a9806a222c3f08fc100d60cba053c55d014b029400b409f802e064c0ce86050c160a34053809f1a6e014422840a7902a005c2d286050c16162403580a7006a0cba053c19d232a34b204fc17700ba1a7c8e285c303c2067430290b31afd0266302860b115901ae1e78605002e182c22640518aba005a020c05d04ed005e020819d0b46182c00b4041814e16940498e7702ee06742d180410c16167c03585970fb21a7c028406b81323b92028c193033a024c2d186050c1605dc04f860b0c0a024c2d1819302ee014474882931d2d0146028806b216607848e28f0480d701ac773409f9a9a355c69a809f238a078485940a7a0aa1814305954d209a243400d40a58c0a5022051c4af23f502860118900813f027c6ab8d3522da35a204fc29300d6014474b40999dfe0a4c6b3409585da29b2049c0930c0a182c1758a788127182c16f407f890a11bc01bc56b006e00447db407d82a207d203bc215055501b60368d491d8e0acc1428ebb212e3b3203ac07700ea0b7416d8d4480ef3ab46a082f31d7d01d669e82851d5d01b66a48eb305ba3b1a035c29305ba3c0202ac56b0c0e17c2025c04b05120acc6aa404b9ac20b7476f404381561452020ce77240200d46a640378ada0cec1e6403382ba014c31f81c4805f0e4c23b818506b9008616a805280333cc41428f1e802f005c7778f1f05ba35da00bc0171dd20b646aa4017844e02346b6401584e20af43ad400f80f20422005c11b006e0bdc01980210036006496b878b015e04e4005801506220afc1a9860f001e010402a804b000601e2007c60f01e2014c010817302764b5c0a782230342003c00186cd0d9619d481b816b063200bc9498562801f183c0d0816305ee0c4415f843327860bac0218017215602d40078ebf1d5a0a3c75a400f8c1e003c35e83eb07ba0d1432b864d03fe045413286d30ee5015682480411a7a3514025800300860a3c69f404b8372012a020d3c30076063c0ee94f100061b3200ac2a106a5002e17b802105c206bc4aa8889013210ec005800f002a05b4021851303d500de00d80db006604ec010817306be01042a084a71fd203c48df86750d1202dc385803702d6051429887fd0f8a2ba40b78095028500de2a08fe90d1246fc7d7878505c20be402a82830ee21cd4a4b94e704e602a4167829d006e4c7c193404180420be4057813912aa0432010c041021a0d4c00d80a300410106a3c806d029e0bd40cb801b00d604e403b80db046a00cc9ee8075027601040b540778272065c0a780f103c2081c8fa849b00a622e40a180d51ea200cc09d86e510260d6427a816b06461dc40e682ea80db006ca4592d706bd01ae4b2835f013e0d4a01fc161007e0adc15c8f3080d335b41498f0480b71ad40d5404f87b611ba01fcd611e0a3c442ae82871e15007e112801f02be1034a18807d217e3d4a011c2bb2159005e150860f209210cc0d0803d2301003e001844a80170494001800f06a60b841d3896500661834366807701e2050c086841f05ee059c00b80f7013239dc0da8bad00164822007c00f00430d4c17082f5007e09bc0d78afb0041003e01982a7271e0b8403640038046003c22284490236000c14a804f00b6129c078814301b6126c0a7405b815a028414a8db680070d4c08682e1207202e4001404f852a057c053402f89ca2362011c449023611142248033001e02c405782f9082e00bc170831100b618c4027813901360b8418880330542008c7be89c9179e002c0e5404f809e050a02dc6c529422b2a027c0b1015e00649a48139009e20d498480f0809f0b8418882a10f9e0494011807712b63e8a017c445089200cc09d800f016202bc00c93490142050c078804f0272014c1a9860d05421914017404f878e003c224841707b24c2c3188b9102c900be41888b125f21e42007c4490d7a1afc007804f0d220bec02d80d705c2129c0348033054e0a0c8df85410bca176c4948761036251140a3802f077d01a601f80d680b7013c007844900b61e2c0b882950031016e0078449009e1a44034844901e211240b98449001e013c13481390892013c348800f025e036c05b91bf0e16105c33a813b0d121afc035863906be0b8402d406b81de14c40a284cf0bc5016e7d791bf025e0bec3c2844517ce1dc4054813d0fee068c03e8174809f003c35e84450892013c02d806b04de0a5c036c0ad014236da035c449088a) (ReplayFast.packedGroup 6 0x1b202dc0d300ee046423b8475021a021c112815b04b6052c0ac901700b62084a56405ba782016c4f1414b829645520adc10d010e0aec070815982b606840ac82b31af5056e7928f05057235b2070c119021a405c82691cb1609034e03b811908ee11d40868087022a3f0c06982ab055208ac05680791a1203849d58d7b1ada405c0acc2af034101de23b8475021a021c08a861d0b46186c2ba85cb00ee3f0c03682ab0552218c11586710d91034e0868115010e01b203bc115021a021c036810d022a168c30d85cb0c3a39ac8aa86c908ea11dc23380770582034c1f041459dd23b7c1578ef282870a3c782410b809e0962082c3db01a103fe085811b039e0f24928821b03bd01fe4cd811b00fe051400480071f6e056c2b5846d028502fe40892c0814712cc05185d923f601fc7db80070289028e06a83db014500be032803d005d00de05f80371e7502fe05b8f411e320abc796403789860b2405f803701fe0564787829b069a0414791415989860ad417782791dba3c0c082c03d24fe020403084bd0c72035c0f640ff81fe357c15a8d7881ff0adc1438f0e806f02fc01b82871e8100de6c18037098605ba01bd0ff059218e44ce9471202e00dc05f80ff06d64aa40d14037859200dc046c0f1133900de03c8087011a046c05f84c3180a0dac07a845b16be145401b8988811b046c0438d83017e021c07f8287020a02346718e21009e3bc207fc0ff1e460a1c6b540ff84f20b646bc40bf817e03fc037812f2a9903fe7de80bf898602fc07f80d5059201e46028d5f067a0a6c6b583e707b6114c0f640bf898603fc043819d02b206541ad80be832b130c164806100ca12f40c2825682b3130c043819d01fe0b24073835b017e018425e8639133a426c171939f134d02fe040803d017d03fe016954d005a467c097402d805a0b24173812513722a1205fceb1051a3ae2016cf09017e35d4043910f032a066c0bb8eed1d4a39fc02e85c9005a1f6434f911302b237e40f08bba805b021c0bb802d25720d0c0dd942c817f3c2414982b31dda3c748c782591baa387407f8e51022202fc6fc41a19e220a146b0419f833e3c7c6bb82b31e15067e0cf82d9056e3c120cfcd61053635b20cbc5cb0155028605b80a4813f027c0508f3105e63bba0c9ce450512393a0c7c073280a0a14125418d855601d2017c8df005d061e27981d900a501c64cd803108b6046c07a8515006e0cfc242800700e105be08d80f50905057e0b7815e830b18e484d899282ff03cc07141719c22040471e416f82e209e40b7417182e20a6c1138eda82e305c4771417b85de3c420bac28f051a3cc20b9c2b51de505c61468efc82df057c15a82ef1dad05b60fd8a9e80e303d4038800915c105ae2158a6c82cf059c536842b1735059e21b841f173d058e08d816282cb046c055809902fd058e07a823882bf057c7708ed9055e3baa0afc15f1df60a3c78d415f85120b6c783400b8402002a0aec949001500be017800a80d301a40054027804e002a0abc30d0015055618b800a82a30cac005407180e2002a01fc03f0015053e477800a829b2204005414b838e002a0a3c2290015011e023800a828b0614005414384fe002a09fc885001504f60f4800a804b0094005413b8366002a00ec01d001504e60bd800a826b23fc00541319306002a097c90d001504b6441800a824b1c3c005412183de002a08ecf550015046e29b800a8233136c005411589d2002a086c4e70015042e271800a8213138400540f58a3e002a079c53b001503c608c800a81cf111c00540e58886002a071c55f0015037e2ad800a81b7155400540d78a46002a06ac52100150296052800a80b7016c1188f2481a7154c00540d18e42002a05dc9330176347469340bb820a040c70340b980ca448205bc55d001502d64d8800a80a3014400540af8dfe08ea055c61d002e1852053cf391e2e0ad479f40a5813e028441d82f31e610286143808d1de5027e1b68d768133187400b8f7a8037012c00d40958846005c30e406980c201a2024cecd1d660a3c75d402380923bbc0118d768087010c0c640938f0a150428a406b8c821f22034c51f010222dc26d8482808b0b7c04a401b80d23ba200bc01b002e024c76340278092009a00dc5a30c0a182c00d806b08a202647d680490089026669d8e95011a0262035c6050c16114400d85a30ad60654875806b01331574753406b9d2a0a3474d40518aba3b2a024c36f056e023476f40458aba009e477883b00470a4c785401b8c0a182c00b85a50b46168400d8153033e11442ae8df100be42e4243401b82a6181430584510c1202cc00d80230232083a011c0170b3e181430480a100464e7c022401b82a6078c024801b016615ac30580170b4a067c875860508a2168c2cf85a12252009c7bb90b30142008c18281f9273e4d44028821f164e2c543728e891df2154478b405196765124515402783c602cc0a985a50b46167c0fe802716262a9c0d340278d523c5477b88751d0d006e05980170b4a181430584510b3e168430481c1042e084c01381fd00463ddc4a68305003607e49a88a2b273e245c5d34049802e167c7674027837604640f9401b842e06ec0228b6900464e7a00bc09900a206742cf860b013e006c2cf8099002e064c0538ea2803705dc30585a10b3e16940ce80170036))) (q (q (ReplayFast.packedGroup 6 0x98400d8177008100be03c8d7b000e35b401a804b005e358201ac07900fa35ea017c11510ae0344046402388ee063a003c0070033067c03e801900463c9416c8d7a80470a1c13c8d6c8033067c03e80191aed001e003809f0062000405d847f02d20b24081812902c2046c0519066800f000c0038341004602ec577847f12be04a416481871e761d9404c40078002015c01a802f000e3efa017c02f00af3c2caa6848d0006020c3a78d7700022bbc03d87650ed63cec79c86cf1f5a02a4753402f800600bc01180830352046c577876520cd00be000802f006b040c6b0402fa21a0f6c01884532a99000663080011c9e000c01780e5006a395402b8e490b9e020caa6811b01fe224202bc0011c9e00bc07280571a4e0adc0c44057806a39540008e4f005e02e409240358002393c0c480011c9e00bc07282ef056a0a1c7228e49072e349a017c0011c9e019c72a809d00fe394c0178d2707520e747228e490b1e16ec0398e2b006a015c72e8757074606040be848f1c7a38cc4028e5e80af0004727809d005e349c1d48e4500e638ac01a80671caa0e7472485bb0b1e01fc72980571c0e0cb440b8e3d10e601747ff818102fa12342478e3308fa397a02ec02f1a4e019c72a807f1ca60004727809d0752391471e832d102a22941ce8e490b76133c3aa82fd1cbe01744028e3280af00bc693803900e638ac04e80011c9e0e7472483a91c8a01fc72980671caa38f402b8e3300ba0fb2039c02f1a4e01cc72e80891c7901ce0178d27013a000472783a90dbe007403f80011c9e00bc693809d07521b7c07a8481029238f2017c07f00e600ba04ec0011c9e06240338e5505de0ad41438e451c920ccc69340678002393c0018067076a113203fc001016e393a033c0011c9e000c2268d27076200be05d80c301920662000c417000204340ca400180ce0004722807f1caa0a1415782791a4e39240178e5280ff019c0008e4518c2443c03f8d2705663922033c0011c8a00a4033809d1c920acc69381410173067471e409d80ce00a420b807d81a25532033c0290002391472a8285055e349c8838e4880530434033400180520004192841705ba01f41ad8d26805300a40678d268053032c00083b700cd000601481670d4600040668d98811f027405c83b88053023c0148000811f105c0a1832515b2142c086814c80531adc72a4001882e050c72a832501960f3c03680011a4e07ac01480c51bc6043c72d85b709823e6c0c14001882e050c065806701960f3c72a858f082e050c1d08e49000210142038e5b1bc6252c02f808f0ac202f4719817703c2462c80a91c48197032c0668d99018e53b46f140cb9a4e032c6cc80c51bc6418c05d810d05b9060e0c18e32833336648318de2831302dc7294187892e123c729417b807a4fa20b9c05b028f02dc0ba40138c72218c009408d828e0232094c99d025218e20b6c2eb0041051e0838020808341f483a8040827f02fc83e41379ad6358c2478d56824f0b244ce406d81ca0354036412581ca021a056c0f30a2902ae0bb80f1000902860bb801a801f0b9c007409381ea174c3d48003028e1d2499593d10dae1b44049848101420e447e48e591e26124479a40938dae03d49938fdf0125028609381390cd9020e2e780aa804303c40108a7f25ae283c1068a4a804302b4078899d149602840d6808312720082073cf0b01bb0abc79840ad80060342050ca7b000604fa041c1ad05ae29f2033c0f30299011e577816f004f0b240464003800601e4041814f0006019c04180b702f603c400182c9133a020c03380b70142009c07980e700063f0c88685a3024a481402382810b9a44243af81888143039c0019277016203c4164899d05ce020c03380b701e6183c2fd80a1015a3f1c0cc910d024a481406e80468143000c050918f004d037607d94868143039c00186c103b23f0c013408380ce02dc07880dd0106000c0738bbf0006021c073813703b21b0405041379f86066c0b940dd8006039c03380b701e203748e48fc3010605ca06ec0b701e2039c00180dd0d7a020c5df84f300a5037607880b700ce000c0738bbf01060374360818681bb000c36280a1a4fe05ca041c003059205bc4ce40678006019c0b790fe80cf000c7d680f101ce020c7e1813700fe068c16382cd00ce1abc0b6408381be02dc07880f301ce000c05086c1034a020c7df919f232255342e780110fee045c9ee80dd058e07d425783cd0afa1d143078a9e8143000c050408380063eb4041416f823205ba038c09d00e2099a0d4d54d004501de0b280768343467c01141818302213c180419581ea05fa0b9c1731e1505ee20b803e82eb05cc785817b1dbd05ce0ba8172832709e4785417382e63bba0c6cf191e5a0acc6c1416b8e16002a09fc0f3027d059e0b5816714f105ae20f816a82cf10dc12a80f102cd056e2dc85ed202a24aa0a5c0b71e49051607981168287393c16d8e5481c302dc78240d39d8e3b341578eba80fb064c7244077823202740728119013d01d608c811b00f901b608d810901c5016e02d814505120b6c788405b9dd2050c792401b81e201b408c810d2a9a043405b805b010e006a036c0b700b604340438075021a02dc08a808700b606340f582a905fe038202dc0f1016e0434043811500b60aac036405b821a021c08a805b0552) (ReplayFast.packedGroup 6 0x44c02480fc80330cc40728115146602ac4eb86130532023c761400194a626745248349006a47541818a5500a61e14058872d010212ac391804514660cd4077801d000242a418d40178daa085c0294013801a03c4032400785d6001a006c013012a00340138099041a018c18181150062005c00c8041004500660788018809303c402580f900de02d402a899c804f02542158013001a04540788099004e00c400b800701f6008a006c1e70026025402e80f100922674006821f00c246fc38580810e5a0c1c16b820d00d203bca5f800102a6364c031400d843e017c02d80f10026025402e849b00d60034031406b80260254078805d0092267429880ed00d10126024821f00c225e402d80690506017c28e82d70a6a08cc9bf893d03ca23f440480730b7e1c6c33e8f5100d61e3a024c283022a2d1c10f805b00c2147402f806705a6116c29a81e50e1601a4097893d0dbe012202ec6d503cd00ae3968283022a04d401380790eda00ac6bb4007800e26748e5810701c2015200cc99d00320152009c21f00b9000e00180128107000c0414037800600da04dc003032d02660798154812b000c185408d800603cc04a408b80060d2a044c003034d010e0798042810b000c04c4033800600ca040c003027501fe079848280fb03cc4ae407b81e6293203bc003254901d6079926a80e7000c4874071800619b2034c003147d019e0018a2a80cb000c527406380062852030c0031529017e0018a9680bb000c549405b800629b201ac6770a6a0f1c01a892680b303cc22d811903924f6c25c40578006116c0b7807680ab041c1648f0a804f03cc013404f81d2001a026c0170062008e07980d501c6001c0348567009e008a001c0f3025a000a025c05f00c20512001c003000e044411680850bf9007e148801e809303d43a640378232058a016c02d006d011e0868054808b04541aa404182320902015c0f1005500fe07a8434807b04340c54021804229e201dc16d008900e60798a550a6a19dc24d841d141202cc181811701d200e41788a3327ba267443088bb0fa6085c18f805301b2275a01cc0f314aa19dc29a841d006a294c24d8a09060602cc08b80e9241e087445d89d70ff6085c0298909035e036411081f9146609f41364035818220b2005ca4b14a220e43e2882f1ea222f41a4803514aa19dc907800b055a48d45294035860a085c029813914a608fc10e949f0136275c1658a1e80171a8c10b805305d2002c098834a80171f1445e8a551ee62184385827d00162672017c11d0242046419b83910ce6257a013c14d000d006e05b8f2d000e22dc8028d83031a0a1482a8f408033472c38c8144802f045400b8019004e099c0af803d0102018400d402b8506049a013c115002e006401381750cd2001a013c4170032005c08a803e803300648e58006803305bc00b81150032009c08d80d501c600c400380a5096246a2013c44d00e1005e3b58765022a42dc00b802700ea04a4aa68079068d009e85b8019822a000c00c4017804e005c2ff80f7216e1dac090811502360064085811c804f04543b290b70c1e0a844ce954d01e60b2403c802702ce113409b402781aa053c0714023814a0684003401388b6046403c82e704e205bc0b28d6e800f008c00d8013000e00040438177004e0ac40c8802b016e05d43958065215600d40178dd70202365a01ac98b1c4500be01791ad0fb21f6c34f8873006a3bdc1778f36806b16dc35688e705ce3a9c02c85c2805f39c41778e80805700e44e58146804f008c00d8013000e009c01c89cb0091009e00d80b702e23b2a011c01b016e001c043819d008e3b2a00dc007010e006c0ce80131d8e0d6c75d82891d65006e00380870026016c0328081215600ec00d8ec7210e06440bc401b8026001c02d80652156006c16d80cd1b85006e009800700b6019485580cd1bb1004e0118007003642f401e8087072e02048728063004e0674017803508ee010400d8007217a008c1cb803d21ca02040318087004e0674017803502a2004c046822f00560112017c007010e009c0ce803d21ca0e5c00d84750b5a054419f802f030a08b2020cf0503263c4201ac0351cea385474d8df51e2e01047884035806a0abc6fb8e191d3e3cac73b8041817e434201acf3f1bfa3aa47418e23258217248c440278036034401a8007007a020403190e5072e008c00d90bd0002452c013847502523b1c0778041018e3782020cebb1da604fc7464027804e3b2a01ac007007a02041cb801b005605bc88684771d76004c16480dd045d00be11782c901cd00ae06a801b08ee05fa011c0070562001c043819b072e034c00dc0b7000e49fc01e8001010e0e5c04081770022018c06f801b02de44347e1833f03da0b2407785ad1e6a3c2c7538e8120fa029c3f387db02664b046eb909d1c3d006e0038397016e257c06f80db000e00f40408063009a021c0bb90e5072e02dc93f800103da006c1f48031059203bc0758f0b1d4e375c83e811f01161f9c3db804f0056387a00dcdfb092237d2003c007016e006c01185e102b203441ab4023803617840038001005e0bcc14280231dd100be2f081590bb217742ea8d6d1afe34ec6c182db0d56355423a8d810b1a1d44050815a8037001c00080791ada35ec01785d10b96173c2e68d3b1afe35840c68405092e)) (q (ReplayFast.packedGroup 4 0xc005803b00f20b9c00c801d177e021c04180850136004c0168275003652bc003400d8002003c005c003001a002c10f800100c2017c01082d70a6a2c840d681e500d205ac4ce400d8002000c3c1800d133a002c00a805f035a25fc29982d100ce001c00280ed003e01a200ac003043e002a006c011021a000c07a817f10c600bc00694a9002e084c0054003805200540018a54802b0004011899d001f00c40074003802200040328003133a1c4c00a88991e9e3dcc525400b9492004400080651496002c01c403585d60082018c0010fa23d3c910821f00bd007e00f81da801f013c007402b807e116c07a8109016246fc03680751652009c7ef815728fe43f2013c10d08b600dc01f8785060e0b9407a8043016246fc04880750bbe055a011c03108a60414008811900ad007600082df04e2052c7984019829e35b200bc2e900a5004e00082e70076375c05b8dce80231d3c0004007800e022a006c6ef0e02035c3c1845b015a18945ac924900e201ec9ee8009002201648d881130245001e10f8088800303c40068a51001a03c4525800d000203c4032828314aa045409e8b4714a600d4524806d0099000608a800d01e22674009842b000e005c000802b01ca0cc452a80470cee006412f80ef2ab2287c37f803d015e057422e84bb1c9a) (q (ReplayFast.packedGroup 3 0x116c01f8037005601d45948fdf0066055c87e8009012e3b3c8548672800f00448df80b10ba603d4086817f00520c1c02882a510c6001c9e8932b012601dc1318032800f218c014810d004e00dc0198f34800b0004001800b021a3fe44ce84cf1d96000c7fc800b0bb646fc39b802901620434183878504f60514594812b08be00140038649067201f2005c0010006002c03c82e700220034183808d003a00d400c400d80220c1c046817b263e05cc852828b2621002e000807905ce03d408c807f004600ec00c4003800203d4001800b05ce01e401d800d133a046403f814f1ac500360008011001a29543898065091a) (ReplayFast.packedGroup 0 0x3c4000800b021a000c183878501ea00a48df80b1000a001c267899d004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31644 : (runProg 6 (evenMask 217) (s31644,get4 s31644 0) p31644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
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
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h24 h28 h64 h72 h76 h78 h79 h80 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s31644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1199 u88 88),(R (R Z5100 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,Z6016,Z1975,Z1975⟩,⟨Z2665,(R (R Z7172 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3818,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1406,(R (R Z5178 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u106 Z2183 106),(R (R Z6448 u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2804,(R (R Z7551 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4166 u14 14) u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1592 93),Z5409,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2313 109),Z6722,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u106 Z2989 106),Z7772,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u24 Z996 24),Z4538,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1834,Z5662,Z1834,Z1834⟩,⟨(R u113 Z2517 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1254,(R (R Z5117 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2035,Z6084,Z2035,Z2035⟩,⟨(R u49 Z2682 49),Z7281,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3863,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1457,Z5316,Z1457,Z1457⟩,⟨Z2217,Z6552,Z2217,Z2217⟩,⟨(R Z2839 u103 103),Z7612,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4183 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5459,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2357 109),Z6771,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3023,Z7803,Z3023,Z3023⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4591 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1853,Z5740,Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6954,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,(R (R Z5135 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2051,Z6160,Z2051,Z2051⟩,⟨Z2751,Z7354,Z2751,Z2751⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3886,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1488 93),Z5350,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2241,Z6604,Z2241,Z2241⟩,⟨Z2878,(R Z7707 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z924,Z4280,Z924,Z924⟩,⟨Z1765,Z5521,Z1765,Z1765⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6831 u28 28),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3045,(R (R Z7842 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R u24 Z1108 24),Z4684,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1869,Z5785,Z1869,Z1869⟩,⟨(R u49 Z2587 49),Z6999,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1380,(R (R Z5154 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u109 Z2121 109),(R (R Z6292 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2777,(R Z7490 u28 28),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z4142 u14 14) u78 78),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1528 93),Z5381,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2273,Z6664,Z2273,Z2273⟩,⟨Z2950,Z7741,Z2950,Z2950⟩⟩,⟨⟨Z968,Z4356,Z968,Z968⟩,⟨Z1818,Z5573,Z1818,Z1818⟩,⟨(R u49 Z2490 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3082⟩,⟨⟨Z1148,(R (R Z5083 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1956,Z5856,Z1956,Z1956⟩,⟨Z2628,(R (R Z7052 u64 64) u128 128),Z2628,Z2628⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1205 24),(R (R Z5104 u14 14) u78 78),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1987,(R (R Z6028 u64 64) u128 128),Z1987,Z1987⟩,⟨Z2669,Z7208,Z2669,Z2669⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3830,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1410,(R (R Z5182 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u106 Z2187 106),(R Z6508 u28 28),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2815,(R (R Z7565 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4170 u14 14) u78 78),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1606,Z5414,Z1606,Z1606⟩,⟨(R u109 Z2318 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2994,Z7780,Z2994,Z2994⟩⟩,⟨⟨Z1005,Z4566,Z1005,Z1005⟩,⟨Z1838,Z5676,Z1838,Z1838⟩,⟨Z2522,Z6888,Z2522,Z2522⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),(R (R Z5122 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2039 8),(R (R Z6097 u64 64) u128 128),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2719 113),Z7311,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3873,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1464 u76 76),Z5322,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2223,(R (R Z6565 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u24 Z2844 24),(R (R Z7622 u64 64) u128 128),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z883,(R (R Z4188 u14 14) u78 78),Z883,Z883⟩,⟨(R Z1734 u42 42),Z5464,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u109 Z2363 109),(R Z6795 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3030,(R (R Z7814 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R Z1041 u88 88),Z4612,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1857,Z5751,Z1857,Z1857⟩,⟨(R u113 Z2554 113),Z6962,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1347,(R (R Z5139 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2073,(R Z6192 u28 28),Z2073,Z2073⟩,⟨Z2757,(R (R Z7369 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4127 u14 14) u78 78),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1493 93),Z5362,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2249 12),Z6620,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7716 u28 28),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z929,Z4300,Z929,Z929⟩,⟨Z1786,Z5531,Z1786,Z1786⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6838 u28 28) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3049⟩,⟨⟨Z1127,Z4719,Z1127,Z1127⟩,⟨(R u109 Z1905 109),(R Z5791 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),Z7004,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3370⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1384 u28 28),(R (R Z5159 u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u106 Z2165 106),Z6384,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2781,(R Z7517 u28 28),Z2781,Z2781⟩⟩,⟨⟨Z512,(R (R Z4147 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1535 93),Z5386,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u106 Z2280 106),Z6680,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z2967 u42 42),(R (R Z7747 u64 64) u128 128),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨Z980,Z4378,Z980,Z980⟩,⟨Z1822,Z5581,Z1822,Z1822⟩,⟨(R u49 Z2505 49),Z6859,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3092⟩,⟨⟨Z1161,(R (R Z5087 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1963,Z5960,Z1963,Z1963⟩,⟨Z2645,Z7101,Z2645,Z2645⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5109 u14 14) u78 78),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2001,Z6048,Z2001,Z2001⟩,⟨Z2673,(R (R (R Z7247 u28 28) u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1441,(R (R Z5186 u14 14) u78 78),Z1441,Z1441⟩,⟨Z2198,(R Z6524 u28 28),Z2198,Z2198⟩,⟨Z2822,Z7589,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4174 u14 14) u78 78),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5426,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2323 109),Z6740,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3003,(R (R Z7786 u64 64) u128 128),Z3003,Z3003⟩⟩,⟨⟨Z1023,Z4575,Z1023,Z1023⟩,⟨Z1845,Z5701,Z1845,Z1845⟩,⟨(R u49 Z2526 49),Z6894,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1304,(R (R Z5126 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u8 Z2043 8),(R Z6128 u28 28),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2734,Z7326,Z2734,Z2734⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3877,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1473 29),Z5328,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2230,Z6576,Z2230,Z2230⟩,⟨Z2852,(R Z7695 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z905,Z4262,Z905,Z905⟩,⟨(R u106 Z1749 106),Z5495,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u45 Z2393 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3034,(R (R Z7822 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4627 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1861,(R Z5764 u103 103),Z1861,Z1861⟩,⟨(R u113 Z2558 113),(R Z6984 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1352,(R (R Z5145 u14 14) u78 78),Z1352,Z1352⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z6232 u64 64) u128 128),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2769,Z7381,Z2769,Z2769⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4131 u14 14) u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1500,Z5369,Z1500,Z1500⟩,⟨Z2259,Z6636,Z2259,Z2259⟩,⟨(R u113 Z2921 113),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z934,Z4312,Z934,Z934⟩,⟨Z1799,Z5542,Z1799,Z1799⟩,⟨Z2466,Z6842,Z2466,Z2466⟩,Z3054⟩,⟨⟨Z1139,(R (R Z5074 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1936,Z5808,Z1936,Z1936⟩,⟨(R u113 Z2605 113),Z7016,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,(R (R Z5163 u14 14) u78 78),Z1390,Z1390⟩,⟨(R u106 Z2174 106),Z6416,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2785,(R (R Z7530 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4152 u14 14) u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1566 29),(R Z5391 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2297 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,Z7757,Z2979,Z2979⟩⟩,⟨⟨Z985,Z4384,Z985,Z985⟩,⟨Z1826,Z5615,Z1826,Z1826⟩,⟨(R u113 Z2509 113),Z6864,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3099 u128 128)⟩,⟨⟨Z1190,(R (R Z5091 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1967,Z5980,Z1967,Z1967⟩,⟨Z2652,(R (R (R Z7127 u28 28) u64 64) u128 128),Z2652,Z2652⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5113 u14 14) u78 78),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2031,Z6068,Z2031,Z2031⟩,⟨Z2677,(R (R Z7271 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R Z244 u77 77),Z3858,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1448,(R (R Z5190 u14 14) u78 78),Z1448,Z1448⟩,⟨Z2210,Z6540,Z2210,Z2210⟩,⟨Z2835,Z7598,Z2835,Z2835⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R (R Z4179 u14 14) u78 78),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5448,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2331 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3011,(R (R Z7796 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z1030,Z4584,Z1030,Z1030⟩,⟨Z1849,Z5715,Z1849,Z1849⟩,⟨(R u49 Z2530 49),(R (R Z6931 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1330 u28 28),(R (R (R Z5130 u14 14) u78 78) u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2047,Z6144,Z2047,Z2047⟩,⟨Z2744,(R Z7346 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u79 Z340 79),Z3882,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1483 29),Z5336,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2237,Z6592,Z2237,Z2237⟩,⟨(R Z2861 u64 64),(R Z7703 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z920,Z4272,Z920,Z920⟩,⟨Z1754,Z5503,Z1754,Z1754⟩,⟨(R u109 Z2411 109),Z6812,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3041,(R (R Z7831 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨Z1091,(R Z4647 u103 103),Z1091,Z1091⟩,⟨Z1865,Z5776,Z1865,Z1865⟩,⟨(R u49 Z2577 49),Z6992,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1357,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1357,Z1357⟩,⟨(R u45 Z2096 45),Z6276,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2773,(R (R Z7391 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4136 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1505 29),Z5377,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2263 u42 42),(R (R Z6649 u64 64) u128 128),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u113 Z2934 113),Z7734,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z959,Z4332,Z959,Z959⟩,⟨(R Z1813 u103 103),Z5550,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u80 Z2474 80),Z6849,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R Z1144 u88 88),(R (R Z5078 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1948,(R Z5833 u103 103),Z1948,Z1948⟩,⟨(R u113 Z2615 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3810,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1395,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1395,Z1395⟩,⟨(R u106 Z2178 106),Z6432,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2796,Z7546,Z2796,Z2796⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5404,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2301 45),Z6713,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2985,(R (R Z7767 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u24 Z990 24),Z4448,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1830,Z5650,Z1830,Z1830⟩,⟨(R u113 Z2513 113),Z6872,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z1195 u88 88),(R (R Z5096 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1971,Z6000,Z1971,Z1971⟩,⟨Z2660,Z7156,Z2660,Z2660⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1200,(R (R Z5101 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1976,Z6020,Z1976,Z1976⟩,⟨Z2666,Z7180,Z2666,Z2666⟩⟩,⟨⟨(R Z190 u72 72),Z3823,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1407,(R (R Z5179 u14 14) u78 78),Z1407,Z1407⟩,⟨(R u106 Z2184 106),(R Z6496 u28 28),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2807,(R (R Z7556 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4167 u14 14) u78 78),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5410,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2314 109),Z6723,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,Z7774,Z2990,Z2990⟩⟩,⟨⟨Z999,Z4556,Z999,Z999⟩,⟨Z1835,Z5666,Z1835,Z1835⟩,⟨(R u113 Z2518 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1255 29),(R (R Z5118 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2036,Z6088,Z2036,Z2036⟩,⟨(R u113 Z2708 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,Z3864,Z283,Z283⟩,⟨(R Z1460 u76 76),Z5317,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2219,Z6556,Z2219,Z2219⟩,⟨Z2840,Z7613,Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4184 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5460,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2358 109),Z6772,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3026,Z7806,Z3026,Z3026⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4592 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1854,Z5742,Z1854,Z1854⟩,⟨(R u113 Z2551 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1343,(R (R Z5136 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2067,Z6164,Z2067,Z2067⟩,⟨Z2753,Z7356,Z2753,Z2753⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3958,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1489 93),Z5352,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2242,Z6608,Z2242,Z2242⟩,⟨(R Z2887 u128 128),(R Z7708 u28 28),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z926,Z4292,Z926,Z926⟩,⟨Z1770,(R Z5524 u103 103),Z1770,Z1770⟩,⟨Z2435,(R Z6832 u28 28),Z2435,Z2435⟩,⟨Z3046,(R (R Z7848 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R u24 Z1111 24),Z4709,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1870,Z5787,Z1870,Z1870⟩,⟨(R u49 Z2588 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1381 u28 28),(R (R Z5155 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2122 109),Z6364,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2778,Z7492,Z2778,Z2778⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4143 u14 14) u78 78),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1530 93),(R Z5382 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2274,Z6668,Z2274,Z2274⟩,⟨Z2953,Z7742,Z2953,Z2953⟩⟩,⟨⟨Z969,Z4358,Z969,Z969⟩,⟨Z1819,Z5574,Z1819,Z1819⟩,⟨(R u49 Z2495 49),Z6856,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3086⟩,⟨⟨(R u24 Z1154 24),(R (R Z5084 u14 14) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1957,Z5867,Z1957,Z1957⟩,⟨Z2640,(R (R Z7067 u64 64) u128 128),Z2640,Z2640⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5105 u14 14) u78 78),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1996,Z6032,Z1996,Z1996⟩,⟨Z2670,Z7218,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z195 1),Z3842,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1411,(R (R Z5183 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u106 Z2188 106),(R Z6512 u28 28),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2817,(R Z7582 u28 28),Z2817,Z2817⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z4171 u14 14) u78 78),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5416,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2319 109),Z6734,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,(R (R Z7781 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u24 Z1008 24),Z4567,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1840,Z5693,Z1840,Z1840⟩,⟨(R u49 Z2523 49),Z6891,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1292 93),(R (R Z5123 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2040 8),(R (R Z6100 u64 64) u128 128),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u113 Z2720 113),(R (R Z7319 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3874,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1465 u76 76),Z5323,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2224,(R (R Z6568 u64 64) u128 128),Z2224,Z2224⟩,⟨Z2846,(R Z7688 u28 28),Z2846,Z2846⟩⟩,⟨⟨Z894,Z4254,Z894,Z894⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨(R u45 Z2383 45),Z6797,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3031,(R (R Z7816 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨Z1042,Z4616,Z1042,Z1042⟩,⟨Z1858,(R Z5753 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2555 113),Z6964,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨Z1348,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1348,Z1348⟩,⟨(R (R Z2078 u72 72) u103 103),Z6212,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2762,Z7370,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4128 u14 14) u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1495 93),Z5363,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2250,Z6624,Z2250,Z2250⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (R Z7717 u28 28) u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z931,Z4302,Z931,Z931⟩,⟨Z1788,Z5532,Z1788,Z1788⟩,⟨(R (R Z2459 u16 16) u64 64),Z6839,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3050⟩,⟨⟨Z1128,Z4720,Z1128,Z1128⟩,⟨(R u109 Z1906 109),(R Z5792 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1385 u28 28),(R (R Z5160 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u106 Z2166 106),(R (R Z6400 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2782,(R (R (R Z7521 u28 28) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4148 u14 14) u78 78),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1554 29),Z5387,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u106 Z2282 106),(R (R Z6688 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z2970 u42 42),Z7748,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z981,Z4380,Z981,Z981⟩,⟨Z1823,Z5584,Z1823,Z1823⟩,⟨(R u113 Z2506 113),Z6861,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3093⟩,⟨⟨Z1167,(R (R Z5088 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1964,Z5964,Z1964,Z1964⟩,⟨Z2649,(R (R Z7106 u64 64) u128 128),Z2649,Z2649⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5110 u14 14) u78 78),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2002,Z6052,Z2002,Z2002⟩,⟨Z2674,Z7259,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1443,(R (R Z5187 u14 14) u78 78),Z1443,Z1443⟩,⟨Z2199,(R Z6528 u28 28),Z2199,Z2199⟩,⟨Z2828,Z7591,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z4175 u14 14) u78 78),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1659,Z5427,Z1659,Z1659⟩,⟨(R u109 Z2325 109),Z6741,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3005,(R (R Z7790 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨Z1024,Z4576,Z1024,Z1024⟩,⟨Z1846,Z5704,Z1846,Z1846⟩,⟨(R u49 Z2527 49),Z6896,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1307,(R (R Z5127 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2044,Z6132,Z2044,Z2044⟩,⟨Z2736,(R (R Z7331 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨Z300,Z3878,Z300,Z300⟩,⟨(R u29 Z1474 29),Z5329,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2232,Z6580,Z2232,Z2232⟩,⟨(R u24 Z2853 24),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z906,Z4264,Z906,Z906⟩,⟨Z1750,Z5496,Z1750,Z1750⟩,⟨(R u45 Z2394 45),(R Z6807 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3035,Z7824,Z3035,Z3035⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4636 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1862,(R Z5765 u103 103),Z1862,Z1862⟩,⟨Z2574,(R Z6987 u28 28),Z2574,Z2574⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1353,(R (R Z5146 u14 14) u78 78),Z1353,Z1353⟩,⟨(R Z2082 u72 72),Z6256,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2770,(R (R Z7382 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4132 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),Z5373,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u12 Z2260 12),Z6640,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2927 113),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z936,Z4316,Z936,Z936⟩,⟨Z1800,(R Z5543 u103 103),Z1800,Z1800⟩,⟨(R u80 Z2468 80),Z6846,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3055⟩,⟨⟨Z1140,(R (R Z5075 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1937,Z5814,Z1937,Z1937⟩,⟨(R u113 Z2612 113),Z7017,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3434⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1391,(R (R Z5164 u14 14) u78 78),Z1391,Z1391⟩,⟨(R u106 Z2175 106),Z6420,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2786,Z7533,Z2786,Z2786⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4154 u14 14) u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1568 29),(R Z5394 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2298 45),Z6704,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2982 106),(R (R Z7758 u64 64) u128 128),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z986,Z4406,Z986,Z986⟩,⟨Z1827,(R Z5628 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2510 113),Z6866,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3100 u128 128)⟩,⟨⟨Z1192,(R (R Z5092 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1968,(R Z5988 u28 28),Z1968,Z1968⟩,⟨Z2653,(R (R Z7136 u64 64) u128 128),Z2653,Z2653⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1219 24),(R (R Z5114 u14 14) u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2032,Z6072,Z2032,Z2032⟩,⟨Z2678,Z7273,Z2678,Z2678⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨Z1450,(R (R Z5191 u14 14) u78 78),Z1450,Z1450⟩,⟨Z2211,Z6541,Z2211,Z2211⟩,⟨(R Z2836 u103 103),(R (R Z7604 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R Z4180 u14 14) u78 78),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5453,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2332 45),Z6756,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3012,Z7797,Z3012,Z3012⟩⟩,⟨⟨Z1031,Z4586,Z1031,Z1031⟩,⟨Z1850,(R Z5717 u103 103),Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6946,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1335,(R (R Z5132 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u8 Z2048 8),Z6148,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2748,(R Z7351 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u79 Z343 79),Z3883,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1484 93),Z5337,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2238,Z6596,Z2238,Z2238⟩,⟨Z2867,(R (R (R Z7704 u28 28) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z921,Z4274,Z921,Z921⟩,⟨(R u106 Z1755 106),Z5504,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z6817 u64 64) u128 128),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3042,(R (R Z7832 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z1095,(R Z4648 u103 103),Z1095,Z1095⟩,⟨Z1866,Z5778,Z1866,Z1866⟩,⟨(R u49 Z2578 49),Z6994,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1358,(R (R Z5151 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6280,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2774,(R (R Z7394 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4138 u14 14) u78 78),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1507 29),Z5378,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u106 Z2269 106),(R (R Z6652 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u113 Z2939 113),Z7735,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z960,Z4336,Z960,Z960⟩,⟨(R Z1814 u103 103),Z5555,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u80 Z2476 80),Z6850,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R Z1145 u88 88),(R (R Z5079 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1951,(R Z5834 u103 103),Z1951,Z1951⟩,⟨(R u113 Z2616 113),Z7028,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3811,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1396,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1396,Z1396⟩,⟨(R u106 Z2179 106),Z6436,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2797,Z7547,Z2797,Z2797⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1583 93),Z5405,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2305 45),Z6715,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u106 Z2986 106),Z7769,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z992,Z4460,Z992,Z992⟩,⟨Z1831,Z5654,Z1831,Z1831⟩,⟨(R u113 Z2514 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z1196 u88 88),(R (R Z5097 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1972,Z6004,Z1972,Z1972⟩,⟨Z2661,(R (R Z7157 u64 64) u128 128),Z2661,Z2661⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1203 24),(R (R Z5102 u14 14) u78 78),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1983,Z6024,Z1983,Z1983⟩,⟨Z2667,Z7182,Z2667,Z2667⟩⟩,⟨⟨(R Z191 u76 76),Z3824,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1408,(R (R Z5180 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u106 Z2185 106),(R Z6500 u28 28),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2809,Z7558,Z2809,Z2809⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4168 u14 14) u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1594 93),Z5411,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2315 109),Z6724,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u106 Z2991 106),(R (R Z7775 u64 64) u128 128),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4559 u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1836,Z5670,Z1836,Z1836⟩,⟨(R u113 Z2519 113),Z6885,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨(R u93 Z1281 93),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2037 8),Z6092,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2713 113),Z7284,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨(R Z1462 u76 76),Z5318,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2220,Z6560,Z2220,Z2220⟩,⟨Z2841,Z7616,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4186 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5461,Z1712,Z1712⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6774,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3028,(R (R Z7807 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z1039,Z4599,Z1039,Z1039⟩,⟨Z1855,Z5747,Z1855,Z1855⟩,⟨(R u113 Z2552 113),(R Z6960 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1344,(R (R Z5137 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2068,(R (R Z6168 u64 64) u128 128),Z2068,Z2068⟩,⟨Z2754,(R (R Z7361 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4125 u14 14) u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1490 93),Z5357,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2247,Z6612,Z2247,Z2247⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7710 u28 28),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z927,Z4294,Z927,Z927⟩,⟨Z1782,Z5526,Z1782,Z1782⟩,⟨(R Z2456 u64 64),(R Z6833 u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3047⟩,⟨⟨Z1114,Z4712,Z1114,Z1114⟩,⟨Z1871,Z5788,Z1871,Z1871⟩,⟨(R u49 Z2589 49),Z7002,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1382 u28 28),(R (R Z5156 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2128 109),Z6368,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2779,Z7494,Z2779,Z2779⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4144 u14 14) u78 78),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1531 93),Z5384,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2276,(R (R Z6672 u64 64) u128 128),Z2276,Z2276⟩,⟨Z2959,Z7743,Z2959,Z2959⟩⟩,⟨⟨Z970,Z4362,Z970,Z970⟩,⟨Z1820,Z5578,Z1820,Z1820⟩,⟨(R u49 Z2496 49),Z6857,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3087⟩,⟨⟨(R u24 Z1155 24),(R (R Z5085 u14 14) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1960,(R (R Z5950 u64 64) u128 128),Z1960,Z1960⟩,⟨Z2642,Z7082,Z2642,Z2642⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z5106 u14 14) u78 78),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1998,Z6036,Z1998,Z1998⟩,⟨Z2671,Z7221,Z2671,Z2671⟩⟩,⟨⟨Z218,Z3843,Z218,Z218⟩,⟨Z1412,(R (R Z5184 u14 14) u78 78),Z1412,Z1412⟩,⟨Z2189,(R Z6516 u28 28),Z2189,Z2189⟩,⟨Z2818,(R (R (R Z7587 u28 28) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4172 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u80 Z1638 80),Z5420,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2320 109),Z6735,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3000,Z7784,Z3000,Z3000⟩⟩,⟨⟨Z1017,Z4568,Z1017,Z1017⟩,⟨Z1843,Z5695,Z1843,Z1843⟩,⟨(R u49 Z2524 49),Z6892,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1293 93),(R (R Z5124 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z6108,Z2041,Z2041⟩,⟨(R u113 Z2726 113),Z7322,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3875,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1468 29),Z5324,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2225,Z6572,Z2225,Z2225⟩,⟨(R u24 Z2847 24),(R Z7689 u28 28),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z900,Z4256,Z900,Z900⟩,⟨(R Z1736 u42 42),(R Z5484 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u45 Z2384 45),Z6799,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3032,(R (R Z7817 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨(R u29 Z1044 29),Z4619,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,Z5757,Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z6966,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,⟨Z1349,(R (R Z5142 u14 14) u78 78),Z1349,Z1349⟩,⟨(R (R Z2079 u72 72) u103 103),Z6216,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2763,Z7373,Z2763,Z2763⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4129 u14 14) u78 78),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u93 Z1497 93),Z5364,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2251 12),(R (R Z6628 u64 64) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R (R Z7722 u28 28) u64 64) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z932,Z4306,Z932,Z932⟩,⟨Z1789,Z5538,Z1789,Z1789⟩,⟨(R (R Z2460 u16 16) u64 64),Z6840,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3051⟩,⟨⟨Z1131,Z4732,Z1131,Z1131⟩,⟨(R Z1920 u103 103),Z5803,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2603 113),Z7011,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1386,(R (R Z5161 u14 14) u78 78),Z1386,Z1386⟩,⟨(R u106 Z2170 106),(R Z6408 u28 28),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2783,Z7522,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z4150 u14 14) u78 78),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1557 29),Z5388,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2285,Z6692,Z2285,Z2285⟩,⟨(R u106 Z2975 106),Z7752,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z983,Z4382,Z983,Z983⟩,⟨Z1824,Z5596,Z1824,Z1824⟩,⟨(R u113 Z2507 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3094⟩,⟨⟨Z1186,(R (R Z5089 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1965,Z5968,Z1965,Z1965⟩,⟨Z2650,(R Z7120 u28 28),Z2650,Z2650⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1216 24),(R (R Z5111 u14 14) u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2003,(R Z6060 u28 28),Z2003,Z2003⟩,⟨Z2675,(R (R Z7264 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z233 65),Z3855,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1444,(R (R Z5188 u14 14) u78 78),Z1444,Z1444⟩,⟨Z2203,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2203,Z2203⟩,⟨Z2831,(R (R Z7596 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R (R Z4176 u14 14) u78 78),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6742,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3006,(R (R Z7793 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z1025,Z4578,Z1025,Z1025⟩,⟨Z1847,Z5708,Z1847,Z1847⟩,⟨(R u49 Z2528 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3679,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1327,(R (R Z5128 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u8 Z2045 8),Z6136,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2742,(R Z7344 u28 28),Z2742,Z2742⟩⟩,⟨⟨(R u8 Z304 8),Z3880,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u29 Z1475 29),Z5330,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2235,Z6584,Z2235,Z2235⟩,⟨(R u24 Z2856 24),(R Z7697 u28 28),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z907,Z4266,Z907,Z907⟩,⟨(R u106 Z1752 106),Z5498,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u45 Z2396 45),Z6810,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3037,(R (R Z7826 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4640 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,Z5774,Z1863,Z1863⟩,⟨Z2575,(R Z6990 u28 28),Z2575,Z2575⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1355,(R (R Z5147 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨Z2771,(R (R Z7387 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4134 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),(R Z5374 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u12 Z2261 12),Z6644,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2928 113),(R (R (R Z7732 u28 28) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z957,Z4318,Z957,Z957⟩,⟨Z1811,Z5547,Z1811,Z1811⟩,⟨(R u80 Z2470 80),(R (R Z6847 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3060⟩,⟨⟨(R Z1142 u88 88),(R (R Z5076 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1940,(R Z5825 u103 103),Z1940,Z1940⟩,⟨(R u113 Z2613 113),Z7020,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3795,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1393,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1393,Z1393⟩,⟨(R u106 Z2176 106),Z6424,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2787,(R (R Z7538 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z554,(R (R Z4155 u14 14) u78 78),Z554,Z554⟩,⟨(R u93 Z1580 93),(R Z5396 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2299 45),(R (R Z6708 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,(R (R Z7762 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z988,Z4412,Z988,Z988⟩,⟨Z1828,(R Z5629 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2511 113),Z6867,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3101 u128 128)⟩,⟨⟨Z1193,(R (R Z5093 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1969,Z5992,Z1969,Z1969⟩,⟨Z2654,(R (R Z7144 u64 64) u128 128),Z2654,Z2654⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z5115 u14 14) u78 78),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2033,Z6076,Z2033,Z2033⟩,⟨Z2679,Z7276,Z2679,Z2679⟩⟩,⟨⟨(R u8 Z250 8),Z3860,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1452,(R (R Z5192 u14 14) u78 78),Z1452,Z1452⟩,⟨Z2212,Z6544,Z2212,Z2212⟩,⟨(R Z2837 u103 103),Z7606,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4181 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5454,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2337 45),(R (R Z6763 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3017,Z7801,Z3017,Z3017⟩⟩,⟨⟨Z1035,Z4587,Z1035,Z1035⟩,⟨Z1851,Z5719,Z1851,Z1851⟩,⟨(R u49 Z2532 49),(R Z6948 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3686,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1336,(R (R Z5133 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u8 Z2049 8),Z6152,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2749,(R (R (R Z7352 u28 28) u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3884,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),Z5339,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2239,(R (R Z6597 u64 64) u128 128),Z2239,Z2239⟩,⟨Z2869,(R Z7705 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z922,Z4276,Z922,Z922⟩,⟨(R u106 Z1756 106),Z5507,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u109 Z2420 109),(R Z6829 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3043,(R (R Z7836 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u24 Z1096 24),Z4679,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1867,Z5780,Z1867,Z1867⟩,⟨(R u49 Z2579 49),Z6995,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1359,(R (R Z5152 u14 14) u78 78),Z1359,Z1359⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6284,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2775,(R (R Z7396 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z459,(R (R Z4139 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1509 29),Z5379,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u106 Z2270 106),Z6656,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2942,Z7739,Z2942,Z2942⟩⟩,⟨⟨Z962,(R Z4340 u103 103),Z962,Z962⟩,⟨Z1815,(R Z5562 u103 103),Z1815,Z1815⟩,⟨(R u80 Z2479 80),Z6851,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z1146,(R (R (R Z5080 u14 14) u78 78) u103 103),Z1146,Z1146⟩,⟨Z1953,(R Z5835 u103 103),Z1953,Z1953⟩,⟨(R u113 Z2617 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3491⟩⟩,⟨⟨⟨Z183,Z3813,Z183,Z183⟩,⟨Z1400,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1400,Z1400⟩,⟨(R u106 Z2180 106),Z6440,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2801,Z7549,Z2801,Z2801⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1590 93),Z5407,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2306 45),(R Z6720 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2987,Z7770,Z2987,Z2987⟩⟩,⟨⟨Z993,Z4468,Z993,Z993⟩,⟨Z1832,Z5657,Z1832,Z1832⟩,⟨(R u113 Z2515 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3105⟩,⟨⟨(R Z1197 u88 88),(R (R Z5098 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1973,Z6008,Z1973,Z1973⟩,⟨Z2662,(R (R Z7162 u64 64) u128 128),Z2662,Z2662⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5103 u14 14) u78 78),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1984,(R (R Z6025 u64 64) u128 128),Z1984,Z1984⟩,⟨Z2668,(R (R Z7187 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3829,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1409,(R (R Z5181 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u106 Z2186 106),(R Z6504 u28 28),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2810,(R (R Z7563 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4169 u14 14) u78 78),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5412,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2316 109),Z6729,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u106 Z2992 106),Z7776,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4560 u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1837,Z5671,Z1837,Z1837⟩,⟨(R u113 Z2521 113),Z6887,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1286 93),(R (R Z5121 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2038,Z6096,Z2038,Z2038⟩,⟨(R u113 Z2714 113),Z7307,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3868,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1463 u76 76),Z5321,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2222,Z6564,Z2222,Z2222⟩,⟨Z2843,(R (R Z7617 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4187 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1733 u42 42),Z5462,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6778 u64 64) u128 128),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3029,(R (R Z7811 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R Z1040 u88 88),Z4608,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1856,Z5748,Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z6961,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1345,(R (R Z5138 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2070,Z6180,Z2070,Z2070⟩,⟨Z2755,Z7362,Z2755,Z2755⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4126 u14 14) u78 78),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1492 93),Z5360,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2248,Z6616,Z2248,Z2248⟩,⟨(R Z2889 u88 88),(R (R (R Z7711 u28 28) u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z928,Z4297,Z928,Z928⟩,⟨Z1783,Z5527,Z1783,Z1783⟩,⟨(R Z2457 u16 16),(R Z6837 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3048⟩,⟨⟨Z1120,Z4716,Z1120,Z1120⟩,⟨(R u45 Z1873 45),(R Z5790 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2590 49),Z7003,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1383 u28 28),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u106 Z2164 106),Z6380,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2780,(R (R Z7500 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4146 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1533 93),Z5385,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u106 Z2279 106),Z6676,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2961,Z7744,Z2961,Z2961⟩⟩,⟨⟨Z979,Z4364,Z979,Z979⟩,⟨Z1821,Z5580,Z1821,Z1821⟩,⟨(R u49 Z2499 49),Z6858,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3088⟩,⟨⟨(R u24 Z1158 24),(R (R Z5086 u14 14) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1962,Z5956,Z1962,Z1962⟩,⟨Z2644,(R (R Z7094 u64 64) u128 128),Z2644,Z2644⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1999,Z6040,Z1999,Z1999⟩,⟨Z2672,(R Z7240 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1440,(R (R Z5185 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2197,(R Z6520 u28 28),Z2197,Z2197⟩,⟨Z2820,Z7588,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4173 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u80 Z1644 80),Z5425,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2322 109),(R Z6737 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3002,Z7785,Z3002,Z3002⟩⟩,⟨⟨Z1018,Z4573,Z1018,Z1018⟩,⟨Z1844,Z5699,Z1844,Z1844⟩,⟨(R u49 Z2525 49),Z6893,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1299 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2042,Z6120,Z2042,Z2042⟩,⟨Z2731,Z7323,Z2731,Z2731⟩⟩,⟨⟨(R Z298 u78 78),Z3876,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1469 29),Z5326,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2229,Z6573,Z2229,Z2229⟩,⟨(R u24 Z2850 24),(R Z7691 u28 28),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z904,Z4260,Z904,Z904⟩,⟨(R Z1737 u42 42),(R Z5485 u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u45 Z2385 45),Z6801,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3033,Z7821,Z3033,Z3033⟩⟩,⟨⟨(R u93 Z1070 93),Z4620,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,(R Z5762 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2557 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3726,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1350,(R (R Z5144 u14 14) u78 78),Z1350,Z1350⟩,⟨(R (R Z2080 u72 72) u103 103),Z6220,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2764,(R (R Z7376 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4130 u14 14) u78 78),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5368,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u12 Z2252 12),Z6632,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u49 Z2895 49),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z933,Z4310,Z933,Z933⟩,⟨Z1791,Z5539,Z1791,Z1791⟩,⟨(R (R Z2461 u16 16) u64 64),Z6841,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3052⟩,⟨⟨Z1138,(R (R Z5073 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1924,Z5804,Z1924,Z1924⟩,⟨(R u113 Z2604 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1388,(R (R Z5162 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u106 Z2171 106),Z6412,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2784,Z7525,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4151 u14 14) u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1564 29),Z5389,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2293 u76 76),Z6696,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u106 Z2978 106),(R (R Z7753 u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z984,Z4383,Z984,Z984⟩,⟨Z1825,Z5598,Z1825,Z1825⟩,⟨(R u113 Z2508 113),Z6863,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3098⟩,⟨⟨Z1187,(R (R Z5090 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1966,Z5976,Z1966,Z1966⟩,⟨Z2651,(R Z7126 u28 28),Z2651,Z2651⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z5112 u14 14) u78 78),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2030,Z6064,Z2030,Z2030⟩,⟨Z2676,Z7265,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z239 65),Z3857,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1446,(R (R Z5189 u14 14) u78 78),Z1446,Z1446⟩,⟨Z2209,Z6536,Z2209,Z2209⟩,⟨(R Z2834 u103 103),Z7597,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z4178 u14 14) u78 78),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5437,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2329,Z6743,Z2329,Z2329⟩,⟨Z3009,(R (R Z7795 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z1029,Z4580,Z1029,Z1029⟩,⟨Z1848,Z5713,Z1848,Z1848⟩,⟨(R u49 Z2529 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1329 u28 28),(R (R Z5129 u14 14) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u8 Z2046 8),Z6140,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2743,(R Z7345 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u8 Z310 8),Z3881,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 Z1477 29),Z5335,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2236,Z6588,Z2236,Z2236⟩,⟨(R u24 Z2859 24),(R Z7698 u28 28),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z908,Z4268,Z908,Z908⟩,⟨(R u106 Z1753 106),Z5500,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u109 Z2409 109),Z6811,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3038,(R (R Z7829 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4644 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,Z5775,Z1864,Z1864⟩,⟨(R u49 Z2576 49),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1356,(R (R Z5148 u14 14) u78 78),Z1356,Z1356⟩,⟨(R u45 Z2095 45),Z6268,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2772,Z7389,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4135 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1504 29),Z5376,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2262 12),Z6648,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u113 Z2933 113),Z7733,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z958,Z4326,Z958,Z958⟩,⟨(R Z1812 u103 103),Z5548,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2472,Z6848,Z2472,Z2472⟩,Z3066⟩,⟨⟨(R Z1143 u88 88),(R (R Z5077 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,(R Z5829 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2614 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3799,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1394,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1394,Z1394⟩,⟨(R u106 Z2177 106),Z6428,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2795,(R (R Z7545 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4156 u14 14) u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1581 93),Z5403,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2300 45),(R (R Z6712 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2984 106),(R (R Z7765 u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z989,Z4432,Z989,Z989⟩,⟨Z1829,Z5648,Z1829,Z1829⟩,⟨(R u113 Z2512 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3102⟩,⟨⟨Z1194,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1194,Z1194⟩,⟨Z1970,Z5996,Z1970,Z1970⟩,⟨Z2659,(R (R Z7151 u64 64) u128 128),Z2659,Z2659⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z5116 u14 14) u78 78),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u8 Z2034 8),Z6080,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2680,(R (R Z7277 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u8 Z251 8),Z3861,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1454,Z5313,Z1454,Z1454⟩,⟨Z2214,Z6548,Z2214,Z2214⟩,⟨(R Z2838 u103 103),(R (R Z7611 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4182 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5455,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6768 u28 28),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3018,(R (R Z7802 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R Z1036 u88 88),Z4588,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1852,(R Z5728 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z6952,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1337,(R (R Z5134 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u8 Z2050 8),Z6156,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2750,Z7353,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z354 8),Z3885,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1486 93),Z5342,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2240,(R (R Z6600 u64 64) u128 128),Z2240,Z2240⟩,⟨Z2872,(R Z7706 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z923,Z4277,Z923,Z923⟩,⟨Z1761,Z5518,Z1761,Z1761⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6830 u28 28),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3044,(R (R Z7841 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u24 Z1107 24),Z4680,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1868,Z5783,Z1868,Z1868⟩,⟨(R u49 Z2586 49),Z6996,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1360,(R (R Z5153 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6288,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2776,(R (R Z7397 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z4140 u14 14) u78 78),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1527 93),Z5380,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u106 Z2271 106),Z6660,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2946,(R (R Z7740 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z967,Z4354,Z967,Z967⟩,⟨(R Z1817 u103 103),(R Z5563 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2482 u128 128),Z6854,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3080⟩,⟨⟨(R Z1147 u88 88),(R (R Z5082 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1954,Z5854,Z1954,Z1954⟩,⟨Z2626,(R (R Z7036 u64 64) u128 128),Z2626,Z2626⟩,Z3493⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3816,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1402,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1402,Z1402⟩,⟨(R u106 Z2182 106),Z6444,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2803,Z7550,Z2803,Z2803⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4165 u14 14) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5408,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2312 45),Z6721,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u106 Z2988 106),Z7771,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u24 Z995 24),Z4476,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1833,Z5660,Z1833,Z1833⟩,⟨(R u113 Z2516 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z1198 u88 88),(R (R Z5099 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1974,Z6012,Z1974,Z1974⟩,⟨Z2663,(R (R Z7166 u64 64) u128 128),Z2663,Z2663⟩,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31644 ok31644)
