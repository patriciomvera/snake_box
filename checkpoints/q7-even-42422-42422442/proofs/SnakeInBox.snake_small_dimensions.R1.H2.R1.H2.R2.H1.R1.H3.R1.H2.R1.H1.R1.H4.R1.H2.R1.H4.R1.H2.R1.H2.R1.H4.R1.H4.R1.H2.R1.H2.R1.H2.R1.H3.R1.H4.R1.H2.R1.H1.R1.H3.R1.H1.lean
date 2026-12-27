import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s38886 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443547829) (lf 1130531062167699512) (lf 57349)) (node (lf 12148056197) (lf 89620802109470) (lf 9445615768031868780592) (lf 12148056197)) (node (lf 4094074909) (lf 1144013271600185396) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068439) (lf 1080976073640476736) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 145140366778372) (lf 2105473) (lf 135247849783323) (lf 145140366778372)) (node (lf 130303739125925) (lf 900809546275553310) (lf 1153051255569743960) (lf 130303739125925)) (node (lf 97926681115943860034904130) (lf 7084369465202851627036) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321431) (lf 127553751547912) (lf 15101321431) (lf 15101321431))) (node (node (lf 1543675923) (lf 3162411) (lf 1062957271447273480) (lf 1543675923)) (node (lf 16174817457) (lf 918834384642531382) (lf 16174817457) (lf 16174817457)) (node (lf 1925323) (lf 8264961087021922041886) (lf 1925323) (lf 1925323)) (node (lf 16443613413) (lf 1130504671472320532) (lf 16443613413) (lf 16443613413))) (node (node (lf 7896026202252887867526) (lf 3359063) (lf 7674584207470803320854) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 1144031966183538774) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101206733) (lf 1080963977804431406) (lf 15101206733) (lf 15101206733)) (node (lf 1080994218402152652) (lf 1130537657895387172) (lf 1080994218402152652) (lf 1080994218402152652)))) (node (node (node (lf 1204359) (lf 17114783959) (lf 138001863344196) (lf 1204359)) (node (lf 12282290311) (lf 109961363914819) (lf 9445624779629170049080) (lf 12282290311)) (node (lf 8523358271) (lf 131954818351176) (lf 8523358271) (lf 8523358271)) (node (lf 778333) (lf 1080980472223924296) (lf 778333) (lf 778333))) (node (node (lf 9887797121270128132100) (lf 3195139) (lf 1108015258624950299) (lf 9887797121270128132100)) (node (lf 61026184060967) (lf 783720904101576748) (lf 61026184060967) (lf 61026184060967)) (node (lf 47833655336967) (lf 1080973872201269276) (lf 47833655336967) (lf 47833655336967)) (node (lf 8657838161) (lf 698140415009931276) (lf 8657838161) (lf 8657838161))) (node (node (lf 10182981059645553156100) (lf 3522869) (lf 1153035862406725640) (lf 10182981059645553156100)) (node (lf 1482805) (lf 963875879145463872) (lf 1482805) (lf 1482805)) (node (lf 100344827885064449117683724) (lf 8265060166213724373022) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986798631) (lf 1130537656821645332) (lf 7986798631) (lf 7986798631))) (node (node (lf 1302683) (lf 3490145) (lf 9445777883324803252246) (lf 1302683)) (node (lf 106115288719541) (lf 864776900563173404) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728595) (lf 1080987067548958766) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 137999850078246) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 2483200005) (lf 16443580601) (lf 108862053744710) (lf 2483200005)) (node (lf 101166882275492) (lf 734173611149213724) (lf 8560226106682844512324) (lf 101166882275492)) (node (lf 17114325151) (lf 6346391615862070296604) (lf 17114325151) (lf 17114325151)) (node (lf 1826971) (lf 1080987070233313366) (lf 1826971) (lf 1826971))) (node (node (lf 7527046286980775231620) (lf 3195149) (lf 1153002877057400840) (lf 7527046286980775231620)) (node (lf 105015105872015) (lf 131952939393068) (lf 105015105872015) (lf 105015105872015)) (node (lf 57729796874311) (lf 1144046257217454108) (lf 57729796874311) (lf 57729796874311)) (node (lf 942187) (lf 1130531059214909452) (lf 942187) (lf 942187))) (node (node (lf 7822122132367603810436) (lf 3522875) (lf 9445471633052583362572) (lf 7822122132367603810436)) (node (lf 134702322573477) (lf 963880284506996808) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898132676) (lf 7084360466799689891884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 197919140266056) (lf 137998776336406) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 86441664369572064459407374) (lf 3285391) (lf 936838888352776228) (lf 86441664369572064459407374)) (node (lf 12953526425) (lf 1008893188150919198) (lf 12953526425) (lf 12953526425)) (node (lf 64327403610133) (lf 8265060178308352278580) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419363537) (lf 882802294390292528) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 2617368583) (lf 1711438234393477180) (lf 1062963871671484496) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 1008913529384468508) (lf 1098987168514900038) (lf 8633859947400709554314)) (node (lf 1153027620231119024) (lf 7895981168451274506268) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241755165) (lf 137999715434504) (lf 6241755165) (lf 6241755165))) (node (node (lf 1433743) (lf 3408159) (lf 1153012772662198280) (lf 1433743)) (node (lf 106114751783085) (lf 864790088998453300) (lf 106114751783085) (lf 106114751783085)) (node (lf 128106595147973) (lf 7527055295275178770462) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 1130517865209397262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 100615582834835) (lf 3342663) (lf 9445669792535699652622) (lf 100615582834835)) (node (lf 34638441930791) (lf 1144026463994478659) (lf 34638441930791) (lf 34638441930791)) (node (lf 14966907023) (lf 8265042159511796252716) (lf 14966907023) (lf 14966907023)) (node (lf 16040960235) (lf 1130504672546062372) (lf 16040960235) (lf 16040960235))) (node (node (lf 319523) (lf 3441021) (lf 9445669805729839185958) (lf 319523)) (node (lf 1564843) (lf 864786796167823406) (lf 1564843) (lf 1564843)) (node (lf 1098999269653250196) (lf 8265060179407863906358) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1990771) (lf 1098975076504469552) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 90119) (lf 69826975260759) (lf 1130534360702631992) (lf 90119)) (node (lf 125906229502117) (lf 95668451606574) (lf 8560226095687728234544) (lf 125906229502117)) (node (lf 499741) (lf 963870386016665654) (lf 499741) (lf 499741)) (node (lf 1108007568553951382) (lf 1080980471687053376) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 2885804043) (lf 8657838145) (lf 1062977065811017832) (lf 2885804043)) (node (lf 103915728511117) (lf 954852741804097566) (lf 9076870070726705397868) (lf 103915728511117)) (node (lf 97926681115943859833552900) (lf 1080963976596471836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827031) (lf 130852286480392) (lf 1827031) (lf 1827031))) (node (node (lf 14161191059) (lf 3506477) (lf 1153029265336860680) (lf 14161191059)) (node (lf 3691421747) (lf 131953610481718) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162635) (lf 7822284265248361283614) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443547813) (lf 1130512368053829652) (lf 16443547813) (lf 16443547813))) (node (node (lf 101165338640532) (lf 3539287) (lf 6789194535126662774806) (lf 101165338640532)) (node (lf 7010591510958326464662) (lf 131956429316192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16174948553) (lf 7822284274044454305838) (lf 16174948553) (lf 16174948553)) (node (lf 1067481769849749676) (lf 1153059504323035172) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1335435) (lf 16577650871) (lf 1130533261996294212) (lf 1335435)) (node (lf 127005875364007) (lf 116561320018004) (lf 9076861034940148318264) (lf 127005875364007)) (node (lf 4228243487) (lf 1008918476918358092) (lf 4228243487) (lf 4228243487)) (node (lf 778315) (lf 9371954905720602493000) (lf 778315) (lf 778315))) (node (node (lf 95118293049483) (lf 3285391) (lf 1153059509154873452) (lf 95118293049483)) (node (lf 34637770711055) (lf 819749694678155308) (lf 34637770711055) (lf 34637770711055)) (node (lf 98531217821732469624815622) (lf 8265060165114212745244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140752589668572) (lf 1130494775330652172) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 99516339626131) (lf 3473719) (lf 134148203937800) (lf 99516339626131)) (node (lf 64324987412517) (lf 1008913531800387648) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724082885) (lf 8265096195010743402526) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 738675561106538518) (lf 15638257863) (lf 15638257863))) (node (node (lf 1946329101) (lf 3228003) (lf 9445480653445977653284) (lf 1946329101)) (node (lf 12953526455) (lf 1008892088639291420) (lf 12953526455) (lf 12953526455)) (node (lf 14295916691) (lf 1080963978207084596) (lf 14295916691) (lf 14295916691)) (node (lf 17114718443) (lf 1062940781927301158) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 11074117765) (lf 140753999134904) (lf 1062958374113345606) (lf 11074117765)) (node (lf 127555698294950) (lf 783715955829489692) (lf 1062957271447437380) (lf 127555698294950)) (node (lf 4362575929) (lf 7084261378811794538524) (lf 4362575929) (lf 4362575929)) (node (lf 2056395) (lf 138000520839195) (lf 2056395) (lf 2056395))) (node (node (lf 9961448981879698046982) (lf 3424531) (lf 82469277843464) (lf 9961448981879698046982)) (node (lf 8781505959783715651750) (lf 819750800632234030) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 57729259986953) (lf 7084324430306089467934) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 1098963530625744908) (lf 1990885) (lf 1990885))) (node (node (lf 7822230220957885309060) (lf 3506497) (lf 882782498684698636) (lf 7822230220957885309060)) (node (lf 134702591025301) (lf 131954817695779) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707854107422429315212) (lf 9371756731943835041836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908967) (lf 1130533258909286422) (lf 1908967) (lf 1908967))) (node (node (lf 999903581552459926) (lf 3195253) (lf 9002947946860493013028) (lf 999903581552459926)) (node (lf 499739) (lf 810742501127651372) (lf 499739) (lf 499739)) (node (lf 102762089264516544363790356) (lf 1080987067951611956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 936845484885409819) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4765048839) (lf 14093889002893308969054) (lf 1130537660848177232) (lf 4765048839)) (node (lf 59926403964965) (lf 131954482839580) (lf 9445804931310846591046) (lf 59926403964965)) (node (lf 581699) (lf 6715398554930970476572) (lf 581699) (lf 581699)) (node (lf 15101304989) (lf 138000520839176) (lf 15101304989) (lf 15101304989))) (node (node (lf 11745222791) (lf 3178789) (lf 1044931877552914440) (lf 11745222791)) (node (lf 1450159) (lf 900827139937992756) (lf 1450159) (lf 1450159)) (node (lf 114362699792580) (lf 1080959578684112926) (lf 114362699792580) (lf 114362699792580)) (node (lf 7047258181) (lf 1130531059349127182) (lf 7047258181) (lf 7047258181))) (node (node (lf 118208171548823) (lf 3375437) (lf 9445795893325266255886) (lf 118208171548823)) (node (lf 65424633258023) (lf 1008922877850550356) (lf 65424633258023) (lf 65424633258023)) (node (lf 999913480043151502) (lf 1080976072298299436) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1941613) (lf 1130512369127571492) (lf 1941613) (lf 1941613))) (node (node (lf 1400995) (lf 3359103) (lf 9445831935316424818726) (lf 1400995)) (node (lf 1466523) (lf 963865987970154542) (lf 1466523) (lf 1466523)) (node (lf 65426915254295) (lf 1080987068085829686) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 1130538758212337712) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 548875) (lf 69826975031351) (lf 1153022670079524920) (lf 548875)) (node (lf 30239724199943) (lf 100066498117686) (lf 9445795912016963928112) (lf 30239724199943)) (node (lf 12685058221) (lf 900825488791502912) (lf 12685058221) (lf 12685058221)) (node (lf 53332287348821) (lf 9371909865326282195008) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 11476787339) (lf 141304358904033) (lf 1099005862830047336) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 1008893184392585246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 117111747289221) (lf 7822284264148849655836) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826975) (lf 135250333057032) (lf 1826975) (lf 1826975))) (node (node (lf 1220629) (lf 3457327) (lf 1062958370958917640) (lf 1220629)) (node (lf 7717969971) (lf 900825489529700416) (lf 7717969971) (lf 7717969971)) (node (lf 59928551710733) (lf 9371810767442782191646) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449944167) (lf 137998642118676) (lf 7449944167) (lf 7449944167))) (node (node (lf 12349284502) (lf 3359067) (lf 7674728322658879438870) (lf 12349284502)) (node (lf 9076653869361651826838) (lf 139654084190334) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1974481) (lf 9371810776238875213870) (lf 1974481) (lf 1974481)) (node (lf 69826438291503) (lf 1130504672680280102) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1089541) (lf 17249001717) (lf 1107993270875504708) (lf 1089541)) (node (lf 15637733541) (lf 123156242301024) (lf 7674737355146901635140) (lf 15637733541)) (node (lf 12953575599) (lf 131955623657556) (lf 12953575599) (lf 12953575599)) (node (lf 1827037) (lf 1080981572004003916) (lf 1827037) (lf 1827037))) (node (node (lf 13758472325) (lf 3514795) (lf 1153055653616320539) (lf 13758472325)) (node (lf 91277957943850287122169894) (lf 900814494413422636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430036103) (lf 8265096193911231774748) (lf 14430036103) (lf 14430036103)) (node (lf 843877) (lf 882790748511567884) (lf 843877) (lf 843877))) (node (node (lf 117108525703317) (lf 3277113) (lf 1108015258624950280) (lf 117108525703317)) (node (lf 64324987297813) (lf 1144019869408149568) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306155323589) (lf 9371909846634584522782) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911015) (lf 792718756635082774) (lf 16040911015) (lf 16040911015))) (node (node (lf 846763051944411276) (lf 3228009) (lf 9445561718239270469668) (lf 846763051944411276)) (node (lf 1515703) (lf 783713206781984798) (lf 1515703) (lf 1515703)) (node (lf 8929188018558074372242) (lf 7896071253637961613364) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372026984762366017710) (lf 1130537658029604902) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 13221798021) (lf 2089211) (lf 1130537660177088582) (lf 13221798021)) (node (lf 3020251147) (lf 864780749122306076) (lf 9003074065242245660740) (lf 3020251147)) (node (lf 8657575985) (lf 7895918118056491204636) (lf 8657575985) (lf 8657575985)) (node (lf 6510321749) (lf 137998104625160) (lf 6510321749) (lf 6510321749))) (node (node (lf 10671480971) (lf 3277079) (lf 936838887815544840) (lf 10671480971)) (node (lf 8781505959233624260750) (lf 918841538044854318) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57730333745221) (lf 7895981169550786134046) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990887) (lf 1153059502712422412) (lf 1990887) (lf 1990887))) (node (node (lf 47830836371463) (lf 3195205) (lf 9445831921022773657612) (lf 47830836371463)) (node (lf 6936804533563976614036) (lf 1144024269602144328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040730823) (lf 7527136367765052981292) (lf 16040730823) (lf 16040730823)) (node (lf 1908965) (lf 1153006726825377814) (lf 1908965) (lf 1908965))) (node (node (lf 6509813789) (lf 3277175) (lf 9076861023945032040484) (lf 6509813789)) (node (lf 417819) (lf 918828892184739884) (lf 417819) (lf 417819)) (node (lf 117112149942421) (lf 7822284278442500816950) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419314385) (lf 96767425839152) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 11208417415) (lf 14093884494345342271550) (lf 127553751547992) (lf 11208417415)) (node (lf 59926672416805) (lf 878296495940796446) (lf 1098992666073038928) (lf 59926672416805)) (node (lf 1630403) (lf 7895990175650529263644) (lf 1630403) (lf 1630403)) (node (lf 1008927826794610844) (lf 138001863180296) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 14027202703) (lf 3309861) (lf 101160975794184) (lf 14027202703)) (node (lf 16174686383) (lf 1008905279020490804) (lf 16174686383) (lf 16174686383)) (node (lf 127557309112516) (lf 7527082316872943042590) (lf 127557309112516) (lf 127557309112516)) (node (lf 7315693605) (lf 1130534357884059662) (lf 7315693605) (lf 7315693605))) (node (node (lf 100615985488019) (lf 3178833) (lf 9445561709443177447444) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 1144030862041055299) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1071978770662473870) (lf 1080987067414741036) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13429720636300764741676) (lf 137999715860516) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 55528894341157) (lf 3473791) (lf 8707691961886615994416) (lf 55528894341157)) (node (lf 2056347) (lf 819754098428919860) (lf 2056347) (lf 2056347)) (node (lf 103367511432038939215151174) (lf 7822320312737077985344) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 882806692436803640) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1204357) (lf 17114783987) (lf 936856485035114564) (lf 1204357)) (node (lf 10847144907794593103878) (lf 105564056256576) (lf 8707746009480191049784) (lf 10847144907794593103878)) (node (lf 1564735) (lf 1008911879848591424) (lf 1564735) (lf 1564735)) (node (lf 1549291054346977364) (lf 8265060189303468556360) (lf 1549291054346977364) (lf 1549291054346977364))) (node (node (lf 24740957888517) (lf 17248821441) (lf 1153059508886437992) (lf 24740957888517)) (node (lf 8707709976289488437388) (lf 131951999082526) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8412670170696942895236) (lf 9371810766343270563868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338129) (lf 140754333728776) (lf 6510338129) (lf 6510338129))) (node (node (lf 46732801122309) (lf 3309873) (lf 1153030364848504840) (lf 46732801122309)) (node (lf 12282388627) (lf 918839888039215168) (lf 12282388627) (lf 12282388627)) (node (lf 59928820162573) (lf 1080973872335487006) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986864231) (lf 1130533258775068692) (lf 7986864231) (lf 7986864231))) (node (node (lf 253979) (lf 3490139) (lf 9445624760937472376854) (lf 253979)) (node (lf 1405158271937331252) (lf 774704908015599644) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 132506252353737) (lf 1080976072432517166) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194347) (lf 1130512369261789222) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 4630585349) (lf 17249001657) (lf 1153059506470518852) (lf 4630585349)) (node (lf 12416589989) (lf 16107372611) (lf 9002902928456405270596) (lf 12416589989)) (node (lf 12819292319) (lf 1144031963297857622) (lf 12819292319) (lf 12819292319)) (node (lf 1810587) (lf 1144046260438679628) (lf 1810587) (lf 1810587))) (node (node (lf 95118293049477) (lf 3227913) (lf 76971719622664) (lf 95118293049477)) (node (lf 131403519221927) (lf 918841537910636588) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933166964805) (lf 1080981568782778396) (lf 48933166964805) (lf 48933166964805)) (node (lf 827427) (lf 936833944040112140) (lf 827427) (lf 827427))) (node (node (lf 99516339626117) (lf 3391803) (lf 9445372553860781031436) (lf 99516339626117)) (node (lf 93091568025196665124454420) (lf 918844288233209928) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130306155323533) (lf 6641611587432091074604) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908841) (lf 891797948437413910) (lf 1908841) (lf 1908841))) (node (node (lf 8117414155484147122316) (lf 3195245) (lf 9445615761434799013924) (lf 8117414155484147122316)) (node (lf 12953526453) (lf 900806797093830686) (lf 12953526453) (lf 12953526453)) (node (lf 46734814781461) (lf 7896107282434980642868) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107185) (lf 1153012774474874918) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1543577607) (lf 7852630077) (lf 114359611883600) (lf 1543577607)) (node (lf 11611234443) (lf 900827138327379996) (lf 8560226107782356140102) (lf 11611234443)) (node (lf 869299194305118384) (lf 6715389547731715719196) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6241820749) (lf 137998641561608) (lf 6241820749) (lf 6241820749))) (node (node (lf 11745222791) (lf 3440925) (lf 882796790993436680) (lf 11745222791)) (node (lf 167129056133164) (lf 131954482987054) (lf 167129056133164) (lf 167129056133164)) (node (lf 48933703852041) (lf 6641611579735509680158) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925315) (lf 792718756098211854) (lf 1925315) (lf 1925315))) (node (node (lf 10256777044239291965458) (lf 3162439) (lf 8707691943194918322190) (lf 10256777044239291965458)) (node (lf 9002857885867424645268) (lf 1008918479804039244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16040681671) (lf 1080969475228434476) (lf 16040681671) (lf 16040681671)) (node (lf 1908937) (lf 792723697592205339) (lf 1908937) (lf 1908937))) (node (node (lf 158336117096476) (lf 3219847) (lf 882796792335859750) (lf 158336117096476)) (node (lf 1548459) (lf 131952939302956) (lf 1548459) (lf 1548459)) (node (lf 1098999269653364932) (lf 7822320307239519846454) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8892402629997261095088) (lf 1062946279485440048) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1188989884648439812) (lf 9445881521099734106302) (lf 138004547862616) (lf 1188989884648439812)) (node (lf 90673421238059478307651620) (lf 819744752982736926) (lf 9445795929609149972560) (lf 90673421238059478307651620)) (node (lf 46734412161093) (lf 7084360458003596869660) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338079) (lf 138002668584968) (lf 6510338079) (lf 6510338079))) (node (node (lf 114361021612172) (lf 3227943) (lf 891820483057057800) (lf 114361021612172)) (node (lf 12953460909) (lf 1144021519816441908) (lf 12953460909) (lf 12953460909)) (node (lf 12175328511995280900106) (lf 1080962877219045406) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906709733) (lf 1130493676355878932) (lf 15906709733) (lf 15906709733))) (node (node (lf 118209782210711) (lf 3391829) (lf 9445669795834234535956) (lf 118209782210711)) (node (lf 93696104730988573316399126) (lf 131955757965398) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 184723389907016) (lf 1080962878292787246) (lf 184723389907016) (lf 184723389907016)) (node (lf 132507057823949) (lf 1130533259848810532) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10773348927598900822020) (lf 107212852977692) (lf 7674728336952530599984) (lf 10773348927598900822020)) (node (lf 4362575917) (lf 954862087250280500) (lf 4362575917) (lf 4362575917)) (node (lf 135804116164807) (lf 9371846814931498893376) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724904574675183108148) (lf 936849887965347896) (lf 13724904574675183108148) (lf 13724904574675183108148)))))) (node (node (node (node (node (lf 90117) (lf 16443416757) (lf 1062950677531951160) (lf 90117)) (node (lf 15369412773) (lf 86871619690526) (lf 891809489148756016) (lf 15369412773)) (node (lf 499765) (lf 864791194214334518) (lf 499765) (lf 499765)) (node (lf 135804116066455) (lf 9371864829330008408128) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1138699) (lf 8658083937) (lf 138005219033176) (lf 1138699)) (node (lf 130303739125901) (lf 900827138461597726) (lf 1153052355081388120) (lf 130303739125901)) (node (lf 97926090784102505085681668) (lf 7527091322972686172188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843423) (lf 138004279394312) (lf 1843423) (lf 1843423))) (node (node (lf 82814444134824463330082835) (lf 3375405) (lf 1071964470836232200) (lf 82814444134824463330082835)) (node (lf 1974449) (lf 954863182198366262) (lf 1974449) (lf 1974449)) (node (lf 1663115) (lf 1080963976730689566) (lf 1663115) (lf 1663115)) (node (lf 15906676933) (lf 882786895388696596) (lf 15906676933) (lf 15906676933))) (node (node (lf 7896026205551489900678) (lf 3408215) (lf 7305658333195195957270) (lf 7896026205551489900678)) (node (lf 135801968418967) (lf 131956428505123) (lf 135801968418967) (lf 135801968418967)) (node (lf 16174948557) (lf 9371765740242601426990) (lf 16174948557) (lf 16174948557)) (node (lf 1080994218402152620) (lf 1130538757407031332) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 1335431) (lf 17114783927) (lf 1044942876092203076) (lf 1335431)) (node (lf 15503646887) (lf 112160387203139) (lf 9445669815625443835960) (lf 15503646887)) (node (lf 4228309039) (lf 1144024266716463176) (lf 4228309039) (lf 4228309039)) (node (lf 761931) (lf 9371900862525073948744) (lf 761931) (lf 761931))) (node (node (lf 10537246859) (lf 3219847) (lf 1108015261108060268) (lf 10537246859)) (node (lf 61026184060943) (lf 878297596391964716) (lf 61026184060943) (lf 61026184060943)) (node (lf 12027736550504451858498) (lf 9371846795140289593372) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 106390194929471084095537232) (lf 738675560435449868) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 86321931657363) (lf 3359031) (lf 127550328864776) (lf 86321931657363)) (node (lf 31339638579237) (lf 963877535526600768) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344827939109294114947084) (lf 1080976071358775326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 6912794663) (lf 1130538756333289492) (lf 6912794663) (lf 6912794663))) (node (node (lf 1269907) (lf 3514795) (lf 9076861016248450646038) (lf 1269907)) (node (lf 12416639157) (lf 900805697582202908) (lf 12416639157) (lf 12416639157)) (node (lf 5839167571) (lf 1144046258425413678) (lf 5839167571) (lf 5839167571)) (node (lf 17114734831) (lf 1044926383417786406) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 4630683653) (lf 17248886969) (lf 138001997561926) (lf 4630683653)) (node (lf 1044936280432230564) (lf 711654507528044572) (lf 8707800059272789360708) (lf 1044936280432230564)) (node (lf 9371810785588483047582) (lf 6420178592157042720796) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1728715) (lf 9371954913417183887446) (lf 1728715) (lf 1728715))) (node (node (lf 1171471) (lf 3244301) (lf 747680004065902600) (lf 1171471)) (node (lf 131404458746023) (lf 131952938606636) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535120453641) (lf 6420241643651337650206) (lf 44535120453641) (lf 44535120453641)) (node (lf 106994141370981130044981282) (lf 1062934733606715404) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7822230220957885309074) (lf 3350935) (lf 9445480640251838119948) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 1008916278633300040) (lf 103916265447589) (lf 103916265447589)) (node (lf 8117504253868195217548) (lf 7379508371979579588652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 197919140249672) (lf 1044920335768289302) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 122606218043535) (lf 3309935) (lf 8560226089090658467876) (lf 122606218043535)) (node (lf 1581241) (lf 131951999778846) (lf 1581241) (lf 1581241)) (node (lf 64327672045637) (lf 1080976072835170356) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419363505) (lf 1130511270421233712) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 4764852231) (lf 1711431637323710524) (lf 1130533262801600592) (lf 4764852231)) (node (lf 1417261) (lf 131951864602652) (lf 1107994367903858758) (lf 1417261)) (node (lf 1153027620096901296) (lf 8264916049926136627228) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 761885) (lf 91269867290632) (lf 761885) (lf 761885))) (node (node (lf 10671480971) (lf 3490079) (lf 882802288551657480) (lf 10671480971)) (node (lf 11879702701) (lf 878307492533633076) (lf 11879702701) (lf 11879702701)) (node (lf 128107132035271) (lf 7822203200455068467230) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 85221681332238) (lf 1876069) (lf 1876069))) (node (node (lf 118207768879251) (lf 3244363) (lf 1107963581578280974) (lf 118207768879251)) (node (lf 31339772698647) (lf 963886874261880899) (lf 31339772698647) (lf 31339772698647)) (node (lf 16040648847) (lf 1080973873275011116) (lf 16040648847) (lf 16040648847)) (node (lf 15906726059) (lf 882795697320525860) (lf 15906726059) (lf 15906726059))) (node (node (lf 352291) (lf 3473789) (lf 1153012772662607910) (lf 352291)) (node (lf 1564827) (lf 900815593186852910) (lf 1564827) (lf 1564827)) (node (lf 1761367) (lf 1080976072969388086) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 1130537658700693552) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 155655) (lf 69826975260727) (lf 1130537659237564472) (lf 155655)) (node (lf 125905692565637) (lf 98966986489908) (lf 9445669811227397324848) (lf 125905692565637)) (node (lf 12953559221) (lf 1008906382290452534) (lf 12953559221) (lf 12953559221)) (node (lf 1108003719927611542) (lf 9371900858127027437632) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 9597722763) (lf 17249067249) (lf 1130533264412213352) (lf 9597722763)) (node (lf 130304812884133) (lf 954849988058832926) (lf 9445804952201567518828) (lf 130304812884133)) (node (lf 117111747322053) (lf 9371765730346996776988) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 138004682096648) (lf 17114587351) (lf 17114587351))) (node (node (lf 12013723795) (lf 3522861) (lf 936857579513495560) (lf 12013723795)) (node (lf 3557187603) (lf 131953609695286) (lf 3557187603) (lf 3557187603)) (node (lf 44535388921869) (lf 7896071241543333707806) (lf 44535388921869) (lf 44535388921869)) (node (lf 15369543845) (lf 936833944576983060) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268885140) (lf 3178841) (lf 7231916392896497319958) (lf 10268885140)) (node (lf 9076653869361651925158) (lf 1144037461594194016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1712329) (lf 7896071250339426730030) (lf 1712329) (lf 1712329)) (node (lf 1080994217999302828) (lf 792724797103849499) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 1335443) (lf 140204310421687) (lf 1071964473856475204) (lf 1335443)) (node (lf 8486322024707295297670) (lf 117657945423939) (lf 9445795916415010439224) (lf 8486322024707295297670)) (node (lf 8523341871) (lf 131955086786636) (lf 8523341871) (lf 8523341871)) (node (lf 778267) (lf 1144046260170244168) (lf 778267) (lf 778267))) (node (node (lf 112710479093899) (lf 3293443) (lf 1108016360619688046) (lf 112710479093899)) (node (lf 61027123585063) (lf 864785697394393132) (lf 61027123585063) (lf 61027123585063)) (node (lf 12027736550504384708614) (lf 1080976071224557596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1153045214564942032) (lf 792718755963994124) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 117108525670547) (lf 3522871) (lf 135247849783304) (lf 117108525670547)) (node (lf 31339638464533) (lf 131954281570368) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886871749) (lf 1080980469405351966) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257831) (lf 1130493676490096662) (lf 15638257831) (lf 15638257831))) (node (node (lf 85837127663780156267462668) (lf 3309923) (lf 6789194542823244169252) (lf 85837127663780156267462668)) (node (lf 106115288719513) (lf 131951865561116) (lf 106115288719513) (lf 106115288719513)) (node (lf 16309215443) (lf 7379562419573154644020) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 1130533259983028262) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13221601413) (lf 135256306679992) (lf 1130533262130511942) (lf 13221601413)) (node (lf 127555698294948) (lf 878297595318222876) (lf 1098986069003272260) (lf 127555698294948)) (node (lf 4362543153) (lf 7379409283991684235292) (lf 4362543153) (lf 4362543153)) (node (lf 1663131) (lf 16845045787) (lf 1663131) (lf 1663131))) (node (node (lf 1215988393071165446) (lf 3195157) (lf 1153003976569045000) (lf 1215988393071165446)) (node (lf 8781442908838841073806) (lf 864786796906020910) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933703852101) (lf 7379472335485979164702) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876163) (lf 1130537656284774412) (lf 1876163) (lf 1876163))) (node (node (lf 1237015) (lf 3522881) (lf 9445624755439914237964) (lf 1237015)) (node (lf 103915996881045) (lf 131954818441288) (lf 103915996881045) (lf 103915996881045)) (node (lf 8707854109071898083468) (lf 7084369473998944649260) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145189) (lf 1130534358420930582) (lf 16175145189) (lf 16175145189))) (node (node (lf 999903581552459918) (lf 3277173) (lf 9076734923155465437220) (lf 999903581552459918)) (node (lf 516147) (lf 819749700382408748) (lf 516147) (lf 516147)) (node (lf 102762974726248130400632852) (lf 1144046258828066868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347153) (lf 936845489918836784) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 10134610055) (lf 14093889002893308969022) (lf 1130538760359821392) (lf 10134610055)) (node (lf 59926403964941) (lf 1144000075715338268) (lf 9445831952908610863174) (lf 59926403964941)) (node (lf 614467) (lf 7084333436405832597532) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 101165472088072) (lf 14832804045) (lf 14832804045))) (node (node (lf 11745353871) (lf 3195173) (lf 1153018270220419080) (lf 11745353871)) (node (lf 16174686383) (lf 918833285130903604) (lf 16174686383) (lf 16174686383)) (node (lf 1044949476249747652) (lf 9371729702649489375262) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047258149) (lf 1062934733740933134) (lf 7047258149) (lf 7047258149))) (node (node (lf 100615582834823) (lf 3457357) (lf 7674584206371291693076) (lf 100615582834823)) (node (lf 65424633258007) (lf 131955623747668) (lf 65424633258007) (lf 65424633258007)) (node (lf 1071971074081079438) (lf 1080980470344876076) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7315742765) (lf 936838892849070116) (lf 7315742765) (lf 7315742765))) (node (node (lf 1466531) (lf 3383707) (lf 7231952435987167510576) (lf 1466531)) (node (lf 2056371) (lf 1008901984243941422) (lf 2056371) (lf 2056371)) (node (lf 65426781003799) (lf 9371954895824997842998) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880275) (lf 1153018270220419099) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 548883) (lf 13798732086116386390102) (lf 1153059505665212472) (lf 548883)) (node (lf 56628540203047) (lf 100065759223862) (lf 7305793459875714990136) (lf 56628540203047)) (node (lf 12685058205) (lf 918839887301017664) (lf 12685058205) (lf 12685058205)) (node (lf 48934106603593) (lf 1080987068756918336) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 7453250302387237781643) (lf 141304358904001) (lf 1130537662458789992) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 1008913529518686238) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8412670172896167502018) (lf 7896071240443822080028) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587295) (lf 138005219033096) (lf 17114587295) (lf 17114587295))) (node (node (lf 46731190509587) (lf 3178801) (lf 1071965570347876360) (lf 46731190509587)) (node (lf 12282405043) (lf 900825483422752832) (lf 12282405043) (lf 12282405043)) (node (lf 51132727140421) (lf 7527172388865490616350) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986815079) (lf 1044920335634071572) (lf 7986815079) (lf 7986815079))) (node (node (lf 12349284500) (lf 3391835) (lf 882787996242837526) (lf 12349284500)) (node (lf 9076653868811560468630) (lf 139654083887171) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14027432137) (lf 8265042160611307880494) (lf 14027432137) (lf 14027432137)) (node (lf 13503584176538450182190) (lf 882796796832153638) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 872488965) (lf 16577896681) (lf 1130538759554515012) (lf 872488965)) (node (lf 12416589991) (lf 123155503644739) (lf 891820484265033796) (lf 12416589991)) (node (lf 12953575583) (lf 1144030863786229844) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 9371909871923351961676) (lf 1810643) (lf 1810643))) (node (node (lf 11611119757) (lf 3547567) (lf 1153055655428358260) (lf 11611119757)) (node (lf 91277957943850287122169870) (lf 900814488306475052) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8486466154191170060422) (lf 1080980469271134236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876645) (lf 891789696731144204) (lf 876645) (lf 876645))) (node (node (lf 99516071190661) (lf 3309881) (lf 1153051255569743880) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 1144019866924638272) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724033677) (lf 1080987066475216926) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781959) (lf 1130504671606538262) (lf 16577781959) (lf 16577781959))) (node (node (lf 990878240020267148) (lf 3260777) (lf 7305793448880598712356) (lf 990878240020267148)) (node (lf 12416639129) (lf 810734804546256926) (lf 12416639129) (lf 12416639129)) (node (lf 1744981) (lf 8265006135112823734324) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 1107976778201088038) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 882795696851353733) (lf 2056435) (lf 1130538759688732742) (lf 882795696851353733)) (node (lf 7181017131) (lf 864776894858919964) (lf 9076861041537218084932) (lf 7181017131)) (node (lf 96718788228421268288241712) (lf 8264852999531353325596) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6510321741) (lf 85221680726024) (lf 6510321741) (lf 6510321741))) (node (node (lf 11745222795) (lf 3326231) (lf 90165859352584) (lf 11745222795)) (node (lf 1450033) (lf 1008901984982138926) (lf 1450033) (lf 1450033)) (node (lf 48933166948361) (lf 8264916051025648255006) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892547) (lf 738675560569667598) (lf 1892547) (lf 1892547))) (node (node (lf 47832447049751) (lf 3227973) (lf 7674521152677973508110) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 954875276826345539) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027382927) (lf 7822284272944942678060) (lf 14027382927) (lf 14027382927)) (node (lf 16175145161) (lf 1153059503383511062) (lf 16175145161) (lf 16175145161))) (node (node (lf 6510092319) (lf 3342711) (lf 9445525690541763067942) (lf 6510092319)) (node (lf 11584834534455200006170) (lf 954857689203769388) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 134705007206597) (lf 7896071254737473241142) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419314353) (lf 138000521166896) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 13355901063) (lf 141304358953199) (lf 138004279394392) (lf 13355901063)) (node (lf 59926672416781) (lf 783715955963707422) (lf 1153035862406791248) (lf 59926672416781)) (node (lf 1663171) (lf 8264925057125391384604) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 108862053597192) (lf 1826911) (lf 1826911))) (node (node (lf 14027202701) (lf 3326245) (lf 1044936275599491080) (lf 14027202701)) (node (lf 12953460909) (lf 131953476263988) (lf 12953460909) (lf 12953460909)) (node (lf 1663051) (lf 7822230222052832739358) (lf 1663051) (lf 1663051)) (node (lf 7852564549) (lf 1153006726288506894) (lf 7852564549) (lf 7852564549))) (node (node (lf 118208171532435) (lf 3244369) (lf 882786896731209748) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 1144030866671910996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1712209) (lf 1144046258291195948) (lf 1712209) (lf 1712209)) (node (lf 132507057873101) (lf 1044925283906158628) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10773132750418740527108) (lf 3506559) (lf 9002839867066505691184) (lf 10773132750418740527108)) (node (lf 9224227824150015983770) (lf 864790094702706740) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 103366625961301253300994070) (lf 7896107289032050409536) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679221) (lf 1130511270958104632) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 1335429) (lf 16577880279) (lf 1130517868833275972) (lf 1335429)) (node (lf 10847144912192639614982) (lf 105563317362752) (lf 9445615772429915291704) (lf 10847144912192639614982)) (node (lf 4362592311) (lf 131954281480256) (lf 4362592311) (lf 4362592311)) (node (lf 1549287205854937160) (lf 1080976074177347656) (lf 1549287205854937160) (lf 1549287205854937160))) (node (node (lf 42334217805837) (lf 1157564758318907584) (lf 1071986464089030764) (lf 42334217805837)) (node (lf 1433647) (lf 131954482855966) (lf 1433647) (lf 1433647)) (node (lf 8412670172895966150788) (lf 7822320292945868685340) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 70925010280529) (lf 698136016963354636) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 10182836931262867980292) (lf 3375413) (lf 114355115524104) (lf 10182836931262867980292)) (node (lf 16308953267) (lf 918839882200670272) (lf 16308953267) (lf 16308953267)) (node (lf 59928551661581) (lf 9371846796239801221150) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927751) (lf 1071941933398343700) (lf 7449927751) (lf 7449927751))) (node (node (lf 221203) (lf 3318163) (lf 8781587010278994346006) (lf 221203)) (node (lf 171527639580724) (lf 783712107270357020) (lf 171527639580724) (lf 171527639580724)) (node (lf 15101206729) (lf 1080980470479093806) (lf 15101206729) (lf 15101206729)) (node (lf 132507192090799) (lf 936839992360697894) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 1409392645) (lf 16577798329) (lf 936857584546742342) (lf 1409392645)) (node (lf 15637815461) (lf 16107724952) (lf 9076689904751377694788) (lf 15637815461)) (node (lf 17114325175) (lf 131956428963936) (lf 17114325175) (lf 17114325175)) (node (lf 1827027) (lf 1080981572540874836) (lf 1827027) (lf 1827027))) (node (node (lf 112710479093893) (lf 3260681) (lf 1152998479010824200) (lf 112710479093893)) (node (lf 131404458762415) (lf 954857684640227372) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729259987013) (lf 9371909845535072895004) (lf 57729259987013) (lf 57729259987013)) (node (lf 876647) (lf 1130517865075179532) (lf 876647) (lf 876647))) (node (node (lf 117108525670533) (lf 3440955) (lf 9445399575458545303564) (lf 117108525670533)) (node (lf 93091568025198314593222676) (lf 954873077803057219) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130306960629957) (lf 7084333445201925619756) (lf 130306960629957) (lf 130306960629957)) (node (lf 197919140266084) (lf 1130512368188047382) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1302559) (lf 3244397) (lf 7674737337554715590692) (lf 1302559)) (node (lf 12416622745) (lf 918821195603345438) (lf 12416622745) (lf 12416622745)) (node (lf 51133264076869) (lf 8265042163909842763828) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419363561) (lf 1153059504457252902) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 2617319431) (lf 1711438234930479196) (lf 138002668650576) (lf 2617319431)) (node (lf 15772000427) (lf 963856087936163868) (lf 9445669823322025230406) (lf 15772000427)) (node (lf 9445602264933595545776) (lf 7084324429206577840156) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 761941) (lf 85222217662472) (lf 761941) (lf 761941))) (node (node (lf 1171591) (lf 3490077) (lf 891803990382395400) (lf 1171591)) (node (lf 167130062790702) (lf 1144009971319988270) (lf 167130062790702) (lf 167130062790702)) (node (lf 57729796874249) (lf 6715398556030482104350) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925283) (lf 882790748645785614) (lf 1925283) (lf 1925283))) (node (node (lf 10256777044238822162438) (lf 3227975) (lf 9445561706144642564110) (lf 10256777044238822162438)) (node (lf 1499191) (lf 131955086876748) (lf 1499191) (lf 1499191)) (node (lf 13624729743) (lf 9371810775139363586092) (lf 13624729743) (lf 13624729743)) (node (lf 7449976939) (lf 792723704772952100) (lf 7449976939) (lf 7449976939))) (node (node (lf 158336117375004) (lf 3375485) (lf 9445615762534310641702) (lf 158336117375004)) (node (lf 1548443) (lf 1144008873553674284) (lf 1548443) (lf 1548443)) (node (lf 990909030104334484) (lf 7896107283534492270646) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445818464107209818288) (lf 1130533260654116912) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1188989884648439812) (lf 9445881521099733975230) (lf 130852286480472) (lf 1188989884648439812)) (node (lf 90673421238059478307651596) (lf 864780749256523806) (lf 9445804936808404729936) (lf 90673421238059478307651596)) (node (lf 46734143692805) (lf 7822230220953321111580) (lf 46734143692805) (lf 46734143692805)) (node (lf 8523604055) (lf 5905801224) (lf 8523604055) (lf 8523604055))) (node (node (lf 114361021612172) (lf 3260711) (lf 936856480001851400) (lf 114361021612172)) (node (lf 132504104607917) (lf 864791188510081078) (lf 132504104607917) (lf 132504104607917)) (node (lf 1679563) (lf 7084369466302363254814) (lf 1679563) (lf 1679563)) (node (lf 16443580645) (lf 747682760227078164) (lf 16443580645) (lf 16443580645))) (node (node (lf 6715326495144419672198) (lf 3424597) (lf 1153002877057957908) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 131955757334595) (lf 101717107859607) (lf 101717107859607)) (node (lf 184724396580940) (lf 7084369475098456277038) (lf 184724396580940) (lf 184724396580940)) (node (lf 132507057823917) (lf 1071946881670430756) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12148121765) (lf 107214463729699) (lf 882802289893998640) (lf 12148121765)) (node (lf 4362575901) (lf 963869286505037876) (lf 4362575901) (lf 4362575901)) (node (lf 118211661586583) (lf 7822338327135587500096) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662549) (lf 1130517868027969592) (lf 16443662549) (lf 16443662549)))))) (node (node (node (node (node (lf 155653) (lf 1103514964915290292) (lf 1130533261190987832) (lf 155653)) (node (lf 15369281669) (lf 94568939978796) (lf 8560181059691454447664) (lf 15369281669)) (node (lf 4094009373) (lf 900819991233364022) (lf 4094009373) (lf 4094009373)) (node (lf 1108007568553951430) (lf 7896161332227578953792) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 1006739467) (lf 8658083905) (lf 140747891277912) (lf 1006739467)) (node (lf 97318390243469) (lf 918823944785068062) (lf 1153055653616320600) (lf 97318390243469)) (node (lf 97926681079912863791333380) (lf 7822239228152575868956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114603743) (lf 129752774836232) (lf 17114603743) (lf 17114603743))) (node (node (lf 10134659219) (lf 3391789) (lf 1098986069003108360) (lf 10134659219)) (node (lf 16174817457) (lf 1008906378532118582) (lf 16174817457) (lf 16174817457)) (node (lf 1679437) (lf 7379562407478526738462) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 882790749048438804) (lf 15906676901) (lf 15906676901))) (node (node (lf 7896026205551422750854) (lf 3424599) (lf 7674593214670058078230) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 131956429054048) (lf 105015642742935) (lf 105015642742935)) (node (lf 1712333) (lf 7379562416274619760686) (lf 1712333) (lf 1712333)) (node (lf 8855504637150434525356) (lf 1153011673150554139) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1597575) (lf 16577781975) (lf 1130531062973005892) (lf 1597575)) (node (lf 15503515783) (lf 116559172534356) (lf 1098979471933505592) (lf 15503515783)) (node (lf 4228309023) (lf 954875281389813836) (lf 4228309023) (lf 4228309023)) (node (lf 761883) (lf 8265105225299742343240) (lf 761883) (lf 761883))) (node (node (lf 11610988683) (lf 3227907) (lf 1130538762238869612) (lf 11610988683)) (node (lf 25841409253391) (lf 810742501865848876) (lf 25841409253391) (lf 25841409253391)) (node (lf 12027664485213765386246) (lf 7822338307344378200092) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1153045214564942032) (lf 1130493675819008012) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 99516071190675) (lf 3408183) (lf 129749620555784) (lf 99516071190675)) (node (lf 64325255864371) (lf 1008911880586788928) (lf 64325255864371) (lf 64325255864371)) (node (lf 100344827939107644646129676) (lf 9371864810638310735902) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040927463) (lf 1153006726691160084) (lf 16040927463) (lf 16040927463))) (node (node (lf 1269899) (lf 3162467) (lf 9445795897723312766998) (lf 1269899)) (node (lf 101717107974297) (lf 918820096091717660) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430150867) (lf 7084369478396991160372) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735727) (lf 1130531060959739942) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 4630814725) (lf 140753999134952) (lf 1044943975603830854) (lf 4630814725)) (node (lf 127555161342116) (lf 878288799225069596) (lf 9445669822222513602628) (lf 127555161342116)) (node (lf 1581121) (lf 6641539521041959993372) (lf 1581121) (lf 1581121)) (node (lf 2056403) (lf 1144046261109768278) (lf 2056403) (lf 2056403))) (node (node (lf 25840603750411) (lf 3162383) (lf 882787994900283400) (lf 25840603750411)) (node (lf 131403384938639) (lf 131954482970668) (lf 131403384938639) (lf 131403384938639)) (node (lf 57730333745223) (lf 6641602572536254922782) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 1130533258238197772) (lf 1892581) (lf 1892581))) (node (node (lf 7822230218758660702340) (lf 3375425) (lf 6789194529629104635916) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 1008916274136809539) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707800064226900869260) (lf 7527082324569524437036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145191) (lf 1130531059885998102) (lf 16175145191) (lf 16175145191))) (node (node (lf 855771350710796430) (lf 3342703) (lf 8707800041680603316260) (lf 855771350710796430)) (node (lf 12953526425) (lf 1144001176972279838) (lf 12953526425) (lf 12953526425)) (node (lf 64327135043605) (lf 1080980470881746996) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507191877809) (lf 891809493645049904) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 2617434119) (lf 2089087) (lf 1071971070926241872) (lf 2617434119)) (node (lf 26941055131685) (lf 131952335355932) (lf 1153030364848652358) (lf 26941055131685)) (node (lf 1597507) (lf 1080958479038251036) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 137999849668616) (lf 15101305045) (lf 15101305045))) (node (node (lf 11745222795) (lf 3211553) (lf 891809487940616200) (lf 11745222795)) (node (lf 132503030849709) (lf 900818892459933748) (lf 132503030849709) (lf 132503030849709)) (node (lf 128107132035269) (lf 7895990176750040891422) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 137998239465486) (lf 7315726437) (lf 7315726437))) (node (node (lf 87421443301511) (lf 3293515) (lf 1152999578523074574) (lf 87421443301511)) (node (lf 65424767508519) (lf 963886881576763476) (lf 65424767508519) (lf 65424767508519)) (node (lf 16040845455) (lf 7822338316140471222316) (lf 16040845455) (lf 16040845455)) (node (lf 16040943787) (lf 1130511269615927332) (lf 16040943787) (lf 16040943787))) (node (node (lf 1351843) (lf 3506557) (lf 9076861025044543668262) (lf 1351843)) (node (lf 2056383) (lf 918829991696367662) (lf 2056383) (lf 2056383)) (node (lf 65426915254343) (lf 1080980471015964726) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 1107982273275625499) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 548871) (lf 69826975162455) (lf 1130538758749208632) (lf 548871)) (node (lf 8412526040113556504708) (lf 98966247596084) (lf 1153018270220746800) (lf 8412526040113556504708)) (node (lf 12953559213) (lf 131953610391606) (lf 12953559213) (lf 12953559213)) (node (lf 1108007568553853078) (lf 8265105220901695832128) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 11476770955) (lf 17249067233) (lf 1071984265065775208) (lf 11476770955)) (node (lf 130303739076749) (lf 963857187447791646) (lf 9076897092324469669996) (lf 130303739076749)) (node (lf 112713432342661) (lf 7379562406379015110684) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038111) (lf 134150821412872) (lf 14967038111) (lf 14967038111))) (node (node (lf 14161207443) (lf 3359023) (lf 108857557303304) (lf 14161207443)) (node (lf 7717953587) (lf 131954483052598) (lf 7717953587) (lf 7717953587)) (node (lf 59928551710789) (lf 8265006123018195828766) (lf 59928551710789) (lf 59928551710789)) (node (lf 9003074085041038983332) (lf 1130517865612050452) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 101165338640532) (lf 3277145) (lf 9445525681745670045718) (lf 101165338640532)) (node (lf 9076653869361651925142) (lf 1144037459110920259) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16175079633) (lf 8265006131814288850990) (lf 16175079633) (lf 16175079633)) (node (lf 1957999) (lf 792724804284579878) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597587) (lf 135805995245751) (lf 1098986071620747332) (lf 1597587)) (node (lf 11879637157) (lf 117660831645782) (lf 9445804923614265196600) (lf 11879637157)) (node (lf 8523341855) (lf 1144026465739718732) (lf 8523341855) (lf 8523341855)) (node (lf 680011) (lf 1080980472492359756) (lf 680011) (lf 680011))) (node (node (lf 10537246853) (lf 3350935) (lf 1153059509289091182) (lf 10537246853)) (node (lf 61026049777679) (lf 864785690951942188) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430052551) (lf 9371864809538799108124) (lf 14430052551) (lf 14430052551)) (node (lf 140752589668560) (lf 828747552983023628) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 86321931657349) (lf 3178809) (lf 140746079010824) (lf 86321931657349)) (node (lf 64325255864357) (lf 131954280783936) (lf 64325255864357) (lf 64325255864357)) (node (lf 112713566560397) (lf 9371900839435329765406) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577847527) (lf 747682760361295894) (lf 16577847527) (lf 16577847527))) (node (node (lf 103914386137229) (lf 3178857) (lf 7674638258362913259556) (lf 103914386137229)) (node (lf 12953526455) (lf 1144000077460652060) (lf 12953526455) (lf 12953526455)) (node (lf 14430134419) (lf 7527136372163099492404) (lf 14430134419) (lf 14430134419)) (node (lf 17114718439) (lf 1071947981182058534) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 11074183301) (lf 140753999036600) (lf 1071965573368102982) (lf 11074183301)) (node (lf 1400875) (lf 810733699330375708) (lf 1107993268392230980) (lf 1400875)) (node (lf 70922862534705) (lf 7526983236581629083676) (lf 70922862534705) (lf 70922862534705)) (node (lf 9224371956932425629850) (lf 138004279394331) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1215997189164187654) (lf 3277077) (lf 882795691481792520) (lf 1215997189164187654)) (node (lf 8781505959783715651726) (lf 900815593925050414) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 57729796874309) (lf 7527046288075924013086) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876131) (lf 1107970729880502284) (lf 1876131) (lf 1876131))) (node (node (lf 30238650327059) (lf 3547567) (lf 1152998479011446796) (lf 30238650327059)) (node (lf 134702859460757) (lf 131954817695811) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027415751) (lf 1080963977670213676) (lf 14027415751) (lf 14027415751)) (node (lf 132506789388489) (lf 1130537656955863062) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 8191210140077751713934) (lf 3162487) (lf 9445669804630327558180) (lf 8191210140077751713934)) (node (lf 516123) (lf 864785696656195628) (lf 516123) (lf 516123)) (node (lf 102762974726246480931749908) (lf 7379562420672666271798) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419347121) (lf 1130517867491098672) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 11208351879) (lf 14093889002893308837950) (lf 1153035864219058256) (lf 11208351879)) (node (lf 33538393350181) (lf 774708756708950046) (lf 1044949469739286608) (lf 33538393350181)) (node (lf 680003) (lf 7527055294175667142684) (lf 680003) (lf 680003)) (node (lf 14832803997) (lf 138001057775624) (lf 14832803997) (lf 14832803997))) (node (node (lf 11879440525) (lf 3227941) (lf 882806686598234120) (lf 11879440525)) (node (lf 12953460911) (lf 954862082686738484) (lf 12953460911) (lf 12953460911)) (node (lf 127556839325892) (lf 7084360459103108497438) (lf 127556839325892) (lf 127556839325892)) (node (lf 7852630117) (lf 1130533258372415502) (lf 7852630117) (lf 7852630117))) (node (node (lf 118207768879239) (lf 3490125) (lf 9445480644649884631060) (lf 118207768879239)) (node (lf 65424633159703) (lf 131955623100483) (lf 65424633159703) (lf 65424633159703)) (node (lf 1071978771065159822) (lf 1080981569856520236) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7315693613) (lf 1130517866685792292) (lf 7315693613) (lf 7315693613))) (node (node (lf 1351717) (lf 3408255) (lf 7674674293757002055728) (lf 1351717)) (node (lf 1400987) (lf 131953073520686) (lf 1400987) (lf 1400987)) (node (lf 65427317907527) (lf 1144046258962284598) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577880243) (lf 1153018272033013808) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13798732086116386390070) (lf 891820488761327684) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 107214598766646) (lf 882806687940509752) (lf 10846928735012479320070)) (node (lf 12684992669) (lf 954868684320047168) (lf 12684992669) (lf 12684992669)) (node (lf 53332287348809) (lf 1144046259633373248) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1155085) (lf 17248952545) (lf 1108013062084804712) (lf 1155085)) (node (lf 8707709976289488486540) (lf 131951998820382) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7822338331541218279556) (lf 8265006121918684200988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843297) (lf 140746078511112) (lf 1843297) (lf 1843297))) (node (node (lf 46732801122323) (lf 3211569) (lf 1098987168514752520) (lf 46732801122323)) (node (lf 12148170899) (lf 900827140743299136) (lf 12148170899) (lf 12148170899)) (node (lf 59928820162629) (lf 7822320294045380313118) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274567) (lf 1130531059751780372) (lf 7047274567) (lf 7047274567))) (node (node (lf 1269787) (lf 3440987) (lf 9445615753738217619478) (lf 1269787)) (node (lf 1515577) (lf 139654084452478) (lf 1515577) (lf 1515577)) (node (lf 15101206733) (lf 1080973873409228846) (lf 15101206733) (lf 15101206733)) (node (lf 1648378493627318318) (lf 1130511269750145062) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 1409359877) (lf 16577896633) (lf 1153029265336860699) (lf 1409359877)) (node (lf 15637815463) (lf 123158389784672) (lf 8560181070686570725444) (lf 15637815463)) (node (lf 17114341567) (lf 1008923974476496982) (lf 17114341567) (lf 17114341567)) (node (lf 1810635) (lf 1080987069562224716) (lf 1810635) (lf 1810635))) (node (node (lf 13758603405) (lf 3178761) (lf 1153059509691744372) (lf 13758603405)) (node (lf 91277957943849737030778894) (lf 900827139401121836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1646665) (lf 9371900838335818137628) (lf 1646665) (lf 1646665)) (node (lf 942181) (lf 891797947766325260) (lf 942181) (lf 942181))) (node (node (lf 117108257235077) (lf 3326265) (lf 1153052355081388040) (lf 117108257235077)) (node (lf 93091568025198314593337380) (lf 1144021520621748288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306960662733) (lf 9371954882630858309662) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577781927) (lf 882790749182656534) (lf 16577781927) (lf 16577781927))) (node (node (lf 990895282651873428) (lf 3309929) (lf 7674728330355460833316) (lf 990895282651873428)) (node (lf 12953526453) (lf 819742003801014302) (lf 12953526453) (lf 12953526453)) (node (lf 48933972369477) (lf 1080969475765305396) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419363565) (lf 1130538757541249062) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1105927) (lf 2056427) (lf 1153030364848504859) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 878307490923020316) (lf 9445831951809099235396) (lf 90068884478223274941366282)) (node (lf 141300197728441) (lf 1080950782456741916) (lf 141300197728441) (lf 141300197728441)) (node (lf 794717) (lf 137998238859272) (lf 794717) (lf 794717))) (node (node (lf 1171595) (lf 3375389) (lf 1062939679260966920) (lf 1171595)) (node (lf 35737416622125) (lf 1008901980485607470) (lf 35737416622125) (lf 35737416622125)) (node (lf 57729259970569) (lf 1080958479172468766) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 1130493675953225742) (lf 1892515) (lf 1892515))) (node (node (lf 10256632915856606773254) (lf 3293509) (lf 7674584203072756809742) (lf 10256632915856606773254)) (node (lf 9002857885867424759956) (lf 963882476215304259) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14966988943) (lf 7896071249239915102252) (lf 14966988943) (lf 14966988943)) (node (lf 1974505) (lf 747687708499165220) (lf 1974505) (lf 1974505))) (node (node (lf 6510092317) (lf 3449251) (lf 9445561719338782097446) (lf 6510092317)) (node (lf 1564861) (lf 963864888458526764) (lf 1564861) (lf 1564861)) (node (lf 121510330671253) (lf 1080969475899523126) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419117745) (lf 1044931880975925296) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 13356032135) (lf 141304358887615) (lf 129749620555803) (lf 13356032135)) (node (lf 33538124849165) (lf 810737553727979550) (lf 9445777915210640457808) (lf 33538124849165)) (node (lf 1728707) (lf 1080959578549895196) (lf 1728707) (lf 1728707)) (node (lf 6510338135) (lf 138001997414408) (lf 6510338135) (lf 6510338135))) (node (node (lf 11812323468) (lf 3162407) (lf 1062950674377408520) (lf 11812323468)) (node (lf 1450157) (lf 131953475477556) (lf 1450157) (lf 1450157)) (node (lf 7181279307) (lf 7896017198347805163550) (lf 7181279307) (lf 7181279307)) (node (lf 7852564517) (lf 1153059502846640142) (lf 7852564517) (lf 7852564517))) (node (node (lf 100615985488007) (lf 3293521) (lf 891794095985967124) (lf 100615985488007)) (node (lf 93696104703966975552176150) (lf 1008923970718318659) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750395977) (lf 7084360467899201519662) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873069) (lf 1130531060825522212) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10773348927599370608674) (lf 3539327) (lf 9445561724836340236336) (lf 10773348927599370608674)) (node (lf 1548349) (lf 900818891721736244) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151126) (lf 8265042170506912530496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 891813891691561016) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1597573) (lf 16577880247) (lf 107758045659163) (lf 1597573)) (node (lf 12282355879) (lf 107215269855296) (lf 891813887195267128) (lf 12282355879)) (node (lf 4362592303) (lf 1144019868669952064) (lf 4362592303) (lf 4362592303)) (node (lf 1549291054346977352) (lf 7896161336625625464904) (lf 1549291054346977352) (lf 1549291054346977352))) (node (node (lf 9887652997285959254020) (lf 3162371) (lf 1099008061853302892) (lf 9887652997285959254020)) (node (lf 61026184060971) (lf 1144003926154002462) (lf 61026184060971) (lf 61026184060971)) (node (lf 1630279) (lf 7896107269240841109532) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 698139315498287116) (lf 6510288977) (lf 6510288977))) (node (node (lf 10182981059645553156114) (lf 3391797) (lf 1044949469739221000) (lf 10182981059645553156114)) (node (lf 16308920467) (lf 954868679756505152) (lf 16308920467) (lf 16308920467)) (node (lf 100344827939109294114947140) (lf 7822338308443889827870) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927719) (lf 1130534358286712852) (lf 7449927719) (lf 7449927719))) (node (node (lf 221195) (lf 3375457) (lf 9445669796933746163734) (lf 221195)) (node (lf 171528109367350) (lf 810733705034629148) (lf 171528109367350) (lf 171528109367350)) (node (lf 16174948553) (lf 1080981569990737966) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735783) (lf 1130517866820010022) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 2483134469) (lf 17248985321) (lf 1130517868967493702) (lf 2483134469)) (node (lf 15637880997) (lf 139648916717694) (lf 9445624786226239815748) (lf 15637880997)) (node (lf 12819226783) (lf 1144037460855996512) (lf 12819226783) (lf 12819226783)) (node (lf 1827019) (lf 1080987070099095636) (lf 1827019) (lf 1827019))) (node (node (lf 112711552835717) (lf 3293449) (lf 1152999578522468360) (lf 112711552835717)) (node (lf 131403384971431) (lf 963864884029186092) (lf 131403384971431) (lf 131403384971431)) (node (lf 40136939708425) (lf 1080987066340999196) (lf 40136939708425) (lf 40136939708425)) (node (lf 942183) (lf 85221547114508) (lf 942183) (lf 942183))) (node (node (lf 117110136348821) (lf 3473723) (lf 9445408582657800060940) (lf 117110136348821)) (node (lf 101716973740197) (lf 954873085252239432) (lf 101716973740197) (lf 101716973740197)) (node (lf 121509793800333) (lf 7527055302971760164908) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621353597059760200) (lf 936833944711200790) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 2080563215) (lf 3309933) (lf 891802892078989348) (lf 2080563215)) (node (lf 1515701) (lf 954849992622374942) (lf 1515701) (lf 1515701)) (node (lf 64327403610181) (lf 1080973873811882036) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074449) (lf 828759098861748272) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4764803079) (lf 1711438234930479164) (lf 1044949473161969744) (lf 4764803079)) (node (lf 11745452171) (lf 1008895937198424092) (lf 1044943972181147718) (lf 11745452171)) (node (lf 1153027620231151800) (lf 7527046286976412385308) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6241820701) (lf 137998775795720) (lf 6241820701) (lf 6241820701))) (node (node (lf 11745353871) (lf 3522845) (lf 91265370996744) (lf 11745353871)) (node (lf 167130062790700) (lf 819754099167117364) (lf 167130062790700) (lf 167130062790700)) (node (lf 57730333745161) (lf 7084333437505344225310) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990851) (lf 891797947900542990) (lf 1990851) (lf 1990851))) (node (node (lf 10256777044239291965446) (lf 3260743) (lf 9445615749340171108366) (lf 10256777044239291965446)) (node (lf 31339772796967) (lf 131955086164035) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040681615) (lf 7527172396562072010796) (lf 16040681615) (lf 16040681615)) (node (lf 7315742795) (lf 1130500274499485732) (lf 7315742795) (lf 7315742795))) (node (node (lf 1335331) (lf 3391869) (lf 891803991590617126) (lf 1335331)) (node (lf 2056381) (lf 810743600639279150) (lf 2056381) (lf 2056381)) (node (lf 1098999269653364884) (lf 8265042165009354391606) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445818464106941382832) (lf 1071953478740197424) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1188989884648439812) (lf 9445881521099197104318) (lf 138004682096728) (lf 1188989884648439812)) (node (lf 90673421238057828838834188) (lf 864777994370547742) (lf 9445831958406169002064) (lf 90673421238057828838834188)) (node (lf 55531042086981) (lf 8264952078723155656732) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376054815) (lf 10402594824) (lf 6376054815) (lf 6376054815))) (node (node (lf 13960085646) (lf 3309863) (lf 107758045659144) (lf 13960085646)) (node (lf 16174686381) (lf 900819991971561526) (lf 16174686381) (lf 16174686381)) (node (lf 15772262603) (lf 7527091324072197799966) (lf 15772262603) (lf 15772262603)) (node (lf 15638241477) (lf 1130494775867523092) (lf 15638241477) (lf 15638241477))) (node (node (lf 7895918115861830975622) (lf 3473749) (lf 9076861015148939018260) (lf 7895918115861830975622)) (node (lf 135802102669479) (lf 131955758227542) (lf 135802102669479) (lf 135802102669479)) (node (lf 184724396580936) (lf 7379517380278345973806) (lf 184724396580936) (lf 184724396580936)) (node (lf 132507057627309) (lf 1130534359360454692) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11611185285) (lf 89620667891740) (lf 8560172052492199690288) (lf 11611185285)) (node (lf 532541) (lf 1008905282778824756) (lf 532541) (lf 532541)) (node (lf 135804653068487) (lf 7896125303430559924288) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662517) (lf 101165472350264) (lf 16443662517) (lf 16443662517)))))) (node (node (node (node (node (lf 548869) (lf 2023543) (lf 1071957876786708536) (lf 548869)) (node (lf 99517413499013) (lf 94568201084972) (lf 9445624775231123537968) (lf 99517413499013)) (node (lf 499757) (lf 918834389742878774) (lf 499757) (lf 499757)) (node (lf 999917328870719638) (lf 8265096213702441074752) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 5033271307) (lf 70927023611969) (lf 140754333728856) (lf 5033271307)) (node (lf 130304007577765) (lf 918821190502998046) (lf 9076861061328427384936) (lf 130304007577765)) (node (lf 97926681115941660810297348) (lf 8264961085922410414108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321375) (lf 138004547862536) (lf 15101321375) (lf 15101321375))) (node (node (lf 12013707411) (lf 3457325) (lf 1107993268392067080) (lf 12013707411)) (node (lf 1466419) (lf 1008913531129298998) (lf 1466419) (lf 1466419)) (node (lf 44535388921925) (lf 7527136360068471586846) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547845) (lf 891797948303196180) (lf 16443547845) (lf 16443547845))) (node (node (lf 101715094462613) (lf 3490135) (lf 9445480645749396258838) (lf 101715094462613)) (node (lf 135801968320663) (lf 131956428505155) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101206729) (lf 7527136368864564609070) (lf 15101206729) (lf 15101206729)) (node (lf 1080994218401956012) (lf 1153011674963247140) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 1204363) (lf 16577781943) (lf 1062957274601717828) (lf 1204363)) (node (lf 100617059360903) (lf 116558433779779) (lf 1153022668267257912) (lf 100617059360903)) (node (lf 8523341879) (lf 963882480644571212) (lf 8523341879) (lf 8523341879)) (node (lf 778323) (lf 1080987069293789256) (lf 778323) (lf 778323))) (node (node (lf 13758472331) (lf 3260675) (lf 1153051255569743899) (lf 13758472331)) (node (lf 61026049810471) (lf 810742495423397932) (lf 61026049810471) (lf 61026049810471)) (node (lf 12027736542807803314182) (lf 7896125283639350624284) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123709958095056) (lf 747682759690207244) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 117108257235091) (lf 3424567) (lf 130849266401288) (lf 117108257235091)) (node (lf 29140480991253) (lf 1008911876090257472) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827939109294114897932) (lf 7896161313535881281566) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577798375) (lf 1153059503249293332) (lf 16577798375) (lf 16577798375))) (node (node (lf 1286173) (lf 3195235) (lf 7674593222366639472676) (lf 1286173)) (node (lf 12416639157) (lf 963856092365504540) (lf 12416639157) (lf 12416639157)) (node (lf 16309199059) (lf 7379517383576880857140) (lf 16309199059) (lf 16309199059)) (node (lf 16175194287) (lf 1062940778772611099) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 10000375941) (lf 1153056760913526968) (lf 1130531063107223622) (lf 10000375941)) (node (lf 127555698213028) (lf 878296495806578716) (lf 1044942872669519940) (lf 127555698213028)) (node (lf 35738222010417) (lf 6715326497336932417564) (lf 35738222010417) (lf 35738222010417)) (node (lf 1728667) (lf 1144046261780856928) (lf 1728667) (lf 1728667))) (node (node (lf 25840603750407) (lf 3244303) (lf 891795194289242120) (lf 25840603750407)) (node (lf 7010555477762724118670) (lf 1144008871808360492) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933166964745) (lf 6715389548831227346974) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925349) (lf 1071941932861472780) (lf 1925349) (lf 1925349))) (node (node (lf 7822230220957683957892) (lf 3408193) (lf 9445561705045130936332) (lf 7822230220957683957892)) (node (lf 134702591025317) (lf 1008916280780783688) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854109071898132620) (lf 1080962878158569516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145191) (lf 1062934734277804054) (lf 16175145191) (lf 16175145191))) (node (node (lf 999886538786652302) (lf 3482023) (lf 8781587017975575740452) (lf 999886538786652302)) (node (lf 1515673) (lf 783720903363379244) (lf 1515673) (lf 1515673)) (node (lf 102762974726248130400632900) (lf 1080981570393391156) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347177) (lf 1130512369932877872) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 4764917767) (lf 70927023792239) (lf 1130534362313244752) (lf 4764917767)) (node (lf 24741897609229) (lf 131951864864796) (lf 9076861042636729712710) (lf 24741897609229)) (node (lf 565315) (lf 9371720694350722990108) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 96767425511432) (lf 15101305037) (lf 15101305037))) (node (node (lf 10671480967) (lf 3244321) (lf 96762929217544) (lf 10671480967)) (node (lf 12953460911) (lf 900818886352986164) (lf 12953460911) (lf 12953460911)) (node (lf 1044949476249747652) (lf 8264925058224903012382) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7852597349) (lf 1044920335231418382) (lf 7852597349) (lf 7852597349))) (node (node (lf 100615985504407) (lf 3342667) (lf 9076861011850404134926) (lf 100615985504407)) (node (lf 65424767508503) (lf 1008922871206674499) (lf 65424767508503) (lf 65424767508503)) (node (lf 1071978771065159878) (lf 8265060173910305767468) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9224444023324234301610) (lf 891802896575283236) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1368227) (lf 3539325) (lf 9445795906519405789222) (lf 1368227)) (node (lf 1466539) (lf 954858788715397166) (lf 1466539) (lf 1466539)) (node (lf 48934106488855) (lf 1080981570527608886) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 1107982275759226928) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 155659) (lf 69826975162423) (lf 1153022668266995739) (lf 155659)) (node (lf 1368103) (lf 107214464548916) (lf 9076861030542101807152) (lf 1368103)) (node (lf 12953559197) (lf 1144014371111813174) (lf 12953559197) (lf 12953559197)) (node (lf 9076798001593970114710) (lf 1080981571198697536) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13624254603) (lf 17249067201) (lf 1130534363923857512) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1008895937332641822) (lf 9445840980998586548332) (lf 6936768500368374268044)) (node (lf 125908377247941) (lf 7527136358968959959068) (lf 125908377247941) (lf 125908377247941)) (node (lf 2089183) (lf 138005084798984) (lf 2089183) (lf 2089183))) (node (node (lf 7748434236364146507923) (lf 3408175) (lf 1044943972181000200) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 1144014369366499382) (lf 3691405331) (lf 3691405331)) (node (lf 42336231399437) (lf 1080969474288910366) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892455) (lf 85222083985428) (lf 1892455) (lf 1892455))) (node (node (lf 101165338640532) (lf 3342681) (lf 9445561710542689075222) (lf 101165338640532)) (node (lf 9076626847213796245654) (lf 1144037463741677664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843409) (lf 1080969475362652206) (lf 1843409) (lf 1843409)) (node (lf 69826438324271) (lf 1130500274633703462) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 7158066364012550996100) (lf 9372058511608756486326) (lf 1130537660042870852) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 123155503644707) (lf 9445831945212029468728) (lf 12416508069)) (node (lf 12953575607) (lf 1008922874964869204) (lf 12953575607) (lf 12953575607)) (node (lf 12765570287955020955674) (lf 8265105227498765598796) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 11610988677) (lf 3449251) (lf 1130538762775740532) (lf 11610988677)) (node (lf 91276186993368266130636814) (lf 878307491996762156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15503909063) (lf 7896161312436369653788) (lf 15503909063) (lf 15503909063)) (node (lf 140752589652176) (lf 1130504670935449612) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 99516339658901) (lf 3211577) (lf 1099008059235991560) (lf 99516339658901)) (node (lf 64325255864341) (lf 131954483134528) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510062301381) (lf 1080981568916996126) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911047) (lf 1130494776001740822) (lf 16040911047) (lf 16040911047))) (node (node (lf 121506572181645) (lf 3211625) (lf 7674674287159932289060) (lf 121506572181645)) (node (lf 12416639129) (lf 774706007527227422) (lf 12416639129) (lf 12416639129)) (node (lf 16309182611) (lf 7822284277342989189172) (lf 16309182611) (lf 16309182611)) (node (lf 17114718383) (lf 1130534359494672422) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 13221666949) (lf 140753864818872) (lf 1130534361642156102) (lf 13221666949)) (node (lf 3154485291) (lf 819740898585133084) (lf 1153029265337024580) (lf 3154485291)) (node (lf 8657575993) (lf 7822131141761518780444) (lf 8657575993) (lf 8657575993)) (node (lf 1810525) (lf 85221546491912) (lf 1810525) (lf 1810525))) (node (node (lf 1215997190170861574) (lf 3162391) (lf 891802890870751240) (lf 1215997190170861574)) (node (lf 8781505959783715618958) (lf 900827139535339566) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535120437257) (lf 7822194193255813709854) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925351) (lf 1153006726154289164) (lf 1925351) (lf 1925351))) (node (node (lf 47830836371475) (lf 3178821) (lf 9076861010750892507148) (lf 47830836371475)) (node (lf 134702322458773) (lf 131954818703432) (lf 134702322458773) (lf 134702322458773)) (node (lf 14966988999) (lf 7379562415175108132908) (lf 14966988999) (lf 14966988999)) (node (lf 16175145189) (lf 1130538756467507222) (lf 16175145189) (lf 16175145189))) (node (node (lf 4362330141) (lf 3252619) (lf 1153011673150980132) (lf 4362330141)) (node (lf 417835) (lf 900814493675225132) (lf 417835) (lf 417835)) (node (lf 102762974726248130400518164) (lf 7527136373262611120182) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057660081) (lf 96762929217563) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 13355835527) (lf 14093889002892771967038) (lf 1153059507275825232) (lf 13355835527)) (node (lf 26941055082509) (lf 774706001822973982) (lf 1062963868517204048) (lf 26941055082509)) (node (lf 1614019) (lf 7822203199355556839452) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 107762541953032) (lf 14832738461) (lf 14832738461))) (node (node (lf 14026924173) (lf 3260709) (lf 891813885987192840) (lf 14026924173)) (node (lf 132504104607919) (lf 963869282075697204) (lf 132504104607919) (lf 132504104607919)) (node (lf 127557309112518) (lf 7379508364282998194206) (lf 127557309112518) (lf 127557309112518)) (node (lf 7315693637) (lf 1071941932995690510) (lf 7315693637) (lf 7315693637))) (node (node (lf 118209782161559) (lf 3539277) (lf 8707691946493453205524) (lf 118209782161559)) (node (lf 93694038668630720082395158) (lf 131955624009812) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1071978771065127054) (lf 9371909854331165917228) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7315497005) (lf 90170356072484) (lf 7315497005) (lf 7315497005))) (node (node (lf 29140078338053) (lf 3441023) (lf 828759094365454384) (lf 29140078338053)) (node (lf 2056363) (lf 1144009973065302062) (lf 2056363) (lf 2056363)) (node (lf 65426780905495) (lf 7527172407557188288576) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 1153059505128341552) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1106053) (lf 13798700558169410289718) (lf 1130512371275055172) (lf 1106053)) (node (lf 10847144912193109418018) (lf 105563317338147) (lf 8560172056890246201400) (lf 10847144912193109418018)) (node (lf 864795044384964764) (lf 963875883574804544) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332287332425) (lf 7822338331533634011208) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 24740957888523) (lf 17248952513) (lf 1130538761970434152) (lf 24740957888523)) (node (lf 8707709974640019669132) (lf 131952335372318) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8412634141899923931268) (lf 1080969474154692636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338137) (lf 140747891277832) (lf 6510338137) (lf 6510338137))) (node (node (lf 46732801187861) (lf 3244337) (lf 1107994367903711240) (lf 46732801187861)) (node (lf 16308936883) (lf 918839882200645667) (lf 16308936883) (lf 16308936883)) (node (lf 44535388872717) (lf 8265042151815214858270) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274535) (lf 1062934734143586324) (lf 7047274535) (lf 7047274535))) (node (node (lf 237595) (lf 3473755) (lf 891795195497594902) (lf 237595)) (node (lf 35737953558581) (lf 711654513232298012) (lf 35737953558581) (lf 35737953558581)) (node (lf 16174948557) (lf 8265060175009817395246) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735787) (lf 891803996086911014) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 2483101701) (lf 17249001705) (lf 1153029267149291588) (lf 2483101701)) (node (lf 15637880999) (lf 16107462808) (lf 8707755023276515573828) (lf 15637880999)) (node (lf 12819292335) (lf 131955757875286) (lf 12819292335) (lf 12819292335)) (node (lf 2056413) (lf 9371954907919625748556) (lf 2056413) (lf 2056413))) (node (node (lf 13758734477) (lf 3211529) (lf 1153059509825962102) (lf 13758734477)) (node (lf 97318524477583) (lf 918828892922937388) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120453701) (lf 8265105201110486532124) (lf 44535120453701) (lf 44535120453701)) (node (lf 827459) (lf 1130512367516958732) (lf 827459) (lf 827459))) (node (node (lf 117110136316053) (lf 3359035) (lf 1153055653616320520) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 918844286085726280) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510062301325) (lf 1144046257351671838) (lf 121510062301325) (lf 121510062301325)) (node (lf 15503777959) (lf 1130511268676403222) (lf 15503777959) (lf 15503777959))) (node (node (lf 990895282651873420) (lf 3342697) (lf 882795692824231972) (lf 990895282651873420)) (node (lf 106115288703129) (lf 864778000074801182) (lf 106115288703129) (lf 106115288703129)) (node (lf 64327135158341) (lf 9371810779537410097204) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107217) (lf 1153012772662198299) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1006706695) (lf 8658002029) (lf 1153059506604736582) (lf 1006706695)) (node (lf 11745468587) (lf 900805692213452828) (lf 936857580050448454) (lf 11745468587)) (node (lf 141300197695665) (lf 9371657643955939688476) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321693) (lf 85222083428360) (lf 6510321693) (lf 6510321693))) (node (node (lf 10671480967) (lf 3391773) (lf 1153011673150554120) (lf 10671480967)) (node (lf 1369129474381430828) (lf 131953073610798) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 57730333810761) (lf 9371720695450234617886) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990891) (lf 747682759824424974) (lf 1990891) (lf 1990891))) (node (node (lf 10256777031044682629126) (lf 3342661) (lf 9445480641351349747726) (lf 10256777031044682629126)) (node (lf 9002839869819446395028) (lf 1008918473160097859) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040730767) (lf 8265006130714777223212) (lf 16040730767) (lf 16040730767)) (node (lf 16175145161) (lf 1130494776941264932) (lf 16175145161) (lf 16175145161))) (node (node (lf 158333969612828) (lf 3187075) (lf 7305793449980110340134) (lf 158333969612828)) (node (lf 1548467) (lf 1008900884732313644) (lf 1548467) (lf 1548467)) (node (lf 134704470204565) (lf 9371810780636921724982) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107210014928) (lf 1130531061630828592) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 145136138895364) (lf 9445881521099734106334) (lf 129752774836312) (lf 145136138895364)) (node (lf 59926403915789) (lf 810734798842003486) (lf 9076861048134287851600) (lf 59926403915789)) (node (lf 1613893) (lf 9371729701549977747484) (lf 1613893) (lf 1613893)) (node (lf 8523620447) (lf 114359611817992) (lf 8523620447) (lf 8523620447))) (node (node (lf 13959807116) (lf 3211559) (lf 1153022668266995720) (lf 13959807116)) (node (lf 16174686381) (lf 1144013269854871604) (lf 16174686381) (lf 16174686381)) (node (lf 5167996939) (lf 8264952079822667284510) (lf 5167996939) (lf 5167996939)) (node (lf 6778560549) (lf 738675560972320788) (lf 6778560549) (lf 6778560549))) (node (node (lf 118208171532423) (lf 3375445) (lf 9445624759837960749076) (lf 118208171532423)) (node (lf 93696104730989123407757334) (lf 1008923977362178134) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1513262256791060552) (lf 7822230230848925761582) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 130307900154029) (lf 1062939682415673380) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10773348923200854310916) (lf 10939990083) (lf 7305793455477668479024) (lf 10773348923200854310916)) (node (lf 4362575925) (lf 918833290231250996) (lf 4362575925) (lf 4362575925)) (node (lf 103367511432038389123694614) (lf 1080973874617188416) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852433461) (lf 1130512370469748792) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1138823) (lf 17114783975) (lf 107762542116932) (lf 1138823)) (node (lf 11745419399) (lf 109962102767688) (lf 8560181064089500958776) (lf 11745419399)) (node (lf 4362592287) (lf 1008916277895102536) (lf 4362592287) (lf 4362592287)) (node (lf 1549291054346960968) (lf 8265096218100487585864) (lf 1549291054346960968) (lf 1549291054346960968))) (node (node (lf 9887797112474035109892) (lf 3187075) (lf 1130537662727225452) (lf 9887797112474035109892)) (node (lf 26941189316623) (lf 1144001175226966046) (lf 26941189316623) (lf 26941189316623)) (node (lf 56630687899719) (lf 8265042150715703230492) (lf 56630687899719) (lf 56630687899719)) (node (lf 8657838169) (lf 1130484879725854732) (lf 8657838169) (lf 8657838169))) (node (node (lf 10182981059645083369476) (lf 3424565) (lf 1062963868517138440) (lf 10182981059645083369476)) (node (lf 8929043885775664726162) (lf 954870336271843392) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344237589254090412032012) (lf 7896125284738862252062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986798663) (lf 1098963531162615828) (lf 7986798663) (lf 7986798663))) (node (node (lf 1286299) (lf 3408225) (lf 1153003976569585686) (lf 1286299)) (node (lf 171528109367348) (lf 819740904289386524) (lf 171528109367348) (lf 171528109367348)) (node (lf 16175079633) (lf 9371909855430677545006) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 91269867700262) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 4630618117) (lf 17248985273) (lf 108857557303323) (lf 4630618117)) (node (lf 15637881009) (lf 139648178307139) (lf 936856480538820676) (lf 15637881009)) (node (lf 17114325167) (lf 139654084100222) (lf 17114325167) (lf 17114325167)) (node (lf 2056415) (lf 1144046260975550548) (lf 2056415) (lf 2056415))) (node (node (lf 112711552966797) (lf 3326217) (lf 81369766199304) (lf 112711552966797)) (node (lf 131403384971407) (lf 1008900880973979692) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933703852103) (lf 9371954881531346681884) (lf 48933703852103) (lf 48933703852103)) (node (lf 843843) (lf 1044920335097200652) (lf 843843) (lf 843843))) (node (node (lf 6641530511650192507012) (lf 3506491) (lf 7674584201973245181964) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 963880277192015939) (lf 99517816152213) (lf 99517816152213)) (node (lf 130305886822541) (lf 1080959579623637036) (lf 130305886822541) (lf 130305886822541)) (node (lf 1621353597059760200) (lf 85222218203158) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 4228112399) (lf 3162479) (lf 9445624768634053771300) (lf 4228112399)) (node (lf 12416622745) (lf 963857191877132318) (lf 12416622745) (lf 12416622745)) (node (lf 48933972254741) (lf 9371846808334429126708) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074417) (lf 1130504673351368752) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1543626759) (lf 1711438234930348092) (lf 1130531063778312272) (lf 1543626759)) (node (lf 15772016811) (lf 1008892084880957468) (lf 1062958370959065158) (lf 15772016811)) (node (lf 1153027620231151792) (lf 7822194192156302082076) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 761933) (lf 90170355646472) (lf 761933) (lf 761933))) (node (node (lf 1302671) (lf 3359007) (lf 1062940778772611080) (lf 1302671)) (node (lf 11879702701) (lf 819754092724666420) (lf 11879702701) (lf 11879702701)) (node (lf 114912455614661) (lf 7379481342685233922078) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990819) (lf 936833944174329870) (lf 1990819) (lf 1990819))) (node (node (lf 87421443301523) (lf 3293511) (lf 9445624756539425865742) (lf 87421443301523)) (node (lf 31339772796951) (lf 131955087138892) (lf 31339772796951) (lf 31339772796951)) (node (lf 16040845511) (lf 7822320301741961707564) (lf 16040845511) (lf 16040845511)) (node (lf 7449960523) (lf 828752501791981604) (lf 7449960523) (lf 7449960523))) (node (node (lf 303139) (lf 3416479) (lf 9445624769733565399078) (lf 303139)) (node (lf 1564851) (lf 819750799894036526) (lf 1564851) (lf 1564851)) (node (lf 1098995421161226388) (lf 1080973873946099766) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445818463007429755056) (lf 1130534360165761072) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 145140366778374) (lf 9408965512754617893054) (lf 138005084799064) (lf 145140366778374)) (node (lf 97318390292621) (lf 878307491057238046) (lf 1108015258624950360) (lf 97318390292621)) (node (lf 46734412128261) (lf 1080962877084827676) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523603999) (lf 16845045768) (lf 8523603999) (lf 8523603999))) (node (node (lf 13960085644) (lf 3326247) (lf 1044942872669356040) (lf 13960085644)) (node (lf 1581233) (lf 900827140072210486) (lf 1581233) (lf 1581233)) (node (lf 13758980235) (lf 7822239229252087496734) (lf 13758980235) (lf 13758980235)) (node (lf 15638241445) (lf 792718756500865044) (lf 15638241445) (lf 15638241445))) (node (node (lf 7896026205551489900690) (lf 3539285) (lf 9445831925420820168724) (lf 7896026205551489900690)) (node (lf 135802102669463) (lf 1144031961552699459) (lf 135802102669463) (lf 135802102669463)) (node (lf 14027432137) (lf 8264961095818015064110) (lf 14027432137) (lf 14027432137)) (node (lf 130307497500845) (lf 1098968479434702884) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 15369347237) (lf 85772108062748) (lf 9002893910262034235440) (lf 15369347237)) (node (lf 4094074925) (lf 131953476173876) (lf 4094074925) (lf 4094074925)) (node (lf 122609976533143) (lf 8265060184905422045248) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547861) (lf 138001058037816) (lf 16443547861) (lf 16443547861)))))))
set_option maxRecDepth 524288 in
private def p38886 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50c639f942fa6da26b2a16c2a1043150ae23386f30b7a121a306c94312c2129a305c60b0c761832a14c5a50c11509e3f287070dc150962df8486a56311bc958542380b250860ad800500f9507e1b69408a83b250c4db873aa83700dc019913ea8331c7c2f784a8a82f4fcc02e9415936a01f41c8c99b11790e3e1c783df0721504e02f81bd02ad4d660ef9358a8130784a04541183c20d9410d93890e81503e47c88c7939e231aa06c1e10432502e9ca807ca8131c5c032821aa80f078408083630436056c47d9405938223421acc58f26b50d5e1ac83d706ad500e34484ad0c09500633293ff8d021a9a9fec1690d1a18229fdc1310cda17722c6c58d0d061aaa9fcc68f0f4621da97fc43f25fd060e1fe84071a8105fe0c1802102fd4cf6411933c8f1713ec2b445998b32225435647878cca1a9a363c78b0d8e1e1a9fbc27b27eb278c483c9c7120d242e4a6890aa7e71c5439f53f18e1608329f7c5d10c994fb63b087b0a7d7038c01753e9976e2ecc1cb8bb4a7cf10dc1c453e5820a05f29f1c6c50d8e1ec29f0c8990d594aae95582b2a7bf250c4db53dd8e064b929edc71700d24f6639f93d7913e26b20fbc1df007a09dc0fb53d5820a05129e9c6890c994f46184937787a64ddc4ed410d8342043432653cf83ce4f3639a822aa797199c9ad53c98c6218d42b346af87861182356c6af0c621ab29e3c66926b54f164fa894187a625344a053c386e64f064f7892793aa249a9dfc46f0e0e126c33685d72529072e21e81ca8957179423487130e7e26b44eb8959095506de0cf81b6a77b0f0c22c53bb8d0e1a9a9dcc53f0f014ede2d387ee939327644e453b583d2096401753b3894e4ec69c1807ea75f01749c353ad86ca086a9d5c0db01f94ea602e8037270d4e9e45a889f913e256425353a580461b829d1c723094f11a425353a1809e17729cfc46900d212a29cec8ef139727044e5539b87b60fb4147539983ce1cc4370539784364e5695788b4a72712742b4539180f623ae475938f93b222da9c6c9b1122f273c48b538b8e7a08649c4d2af135925d64cd89749227275c4894971a6da25c29c3c469094e4e1603d938392b2275c45a538189b6130473a4f21a0160cac790537f8b8e4df64f0897b93aa25ea9bdc6e110a61fac3265379809e12629bbc9eb126d4dd620e8452a6e70ff442e537188ce12129b7c46909454db64eb8958a6d718e43258542a6d30024050536783be07da9b2c06d26c14d8e201885ca6c301d42b447e790a61f9a9afc4670dd21334242535d89f6150a9adc6830d4d1f9e3f3864ca6b30cac375804103f14d5e37484d10e7d4d561cd935391ea275c49653518d26110443e52b388724aca9a7c66b0916150a9a6c43510a22064447887a8a4f101c3b78860839306840e445218a42188c293534b8ca2185c35144639c26221472341498a02215434787a910fa0f843b34143828600640a4446188c60f5423048a3809e1252450c015114622829a4c9e913394b6617092d8a68f10fc43f53458dfa124a9a1c0810c364c4c45d53418dd607da99fc3b310994cf621d8878a6771c443a05339902e1ad439f533786360fca99ac66b0a8d4cce401884aa66311c4271872909654cbe189838aa65b013c0a2532b809e175c0a25329a62a24ba4c6c9d7135922a6454898d0c354c9e082818090ff214443f5325938224c2991c46f03ca014401753218b4a193298fc7030a76126a98ec66b0c994c6e98c873e9197276446549bf93ae26fa778cef11dde193298cd315135d4c5e3858051092d25564cd8954a62b276447548f38bc6186a083c10707e522b645688f281270694049531393822632988c5530aa20b32987c1e704554c36082817aa61703ac1665309882a06d2983c13b025600ba982c127026a00ba0dac66d03694c0e33585daa60304b401741cb8d22068407581caa5eb067c97a52ff90a21a3c3d7887ca5fb079c39b822aa5f7103c22f48c3939e230a979c66d026217824ddc19f25e523364e088cc9243273c4dd48b39166248297cc9d912a126064f58980a5ef235c4cf490593be24124c3c98113d6276a4c2c9a3130d22be4578984a5eb19bc979c40f036d4bc64aa899b11e14bbe3ac84f0a52f19bc94b52ed878e064a975c169032121e64288878a5d31cfc973c95113b226ba972c7610f054b8e17392d6a5c3247c4ea89e0a5bf095c16452dd9162279296dc9e913b54b662068458a5af0f0422c52d5876e4a72969c1e903d60fca968c25705294ae620d92b891af277c46b52cfa57e114a480c41104ae0b7c0fd92cd0a720a4212ac89f12020952966c1fb08220a3a086c10d03914b2e4a3891d93be2472964c47308ea1932963c309066d4b162d185f4a5870c4c960c25708220fca95fc9dd128d4af66258bb919de4aee209812f25294ae61848372a56f198c42f52b5826e064a959c1a102ce0722958c70709314abe4eb88f4a55b27d4229894b9166252a4d2c89f134a1b0a955d2a710dd4aa61d7816b03214a9e4f88911938e2442486c9eb12194a96082802ea54706840e552a18b4a17724eec9df13b9237e4f588de91c7268c47149e993d627a294fc3b5253b102c22c529b88220a4294cc6c3135a275c4d25297833e02fc20a81b6916322c446d41b5833e04c40da5295833e06d2949c76707da1932948c5010acd) (ReplayFast.packedGroup 6 0x8ac4cd829b1232514aa1cd1c31066472c41e91cd00fe524c03a91af096a1ca423884b30d123db48e3887710ce1d5411a91ad089a118470a513fa87244faa4fc44d07391efe8e1949300ea506c11a91ad089a1efa9d0c56d0c6a13ec24b93a126891efe03b87bf07395276197946e937327644dc5493a37601fc8e084c721a115be27d864c8ad715ac31e856ea8df0d949aa944ca89f0334a10c9d71189271613986ef0a36520249bc91305b124c63ca88ff12862712479c9eb126e0f4a3dfc7bf1261234646887bf938222ea03fd1c300fe0154479807500e6469c8c090d10f7e20ec42091c1239647241b687210bd21f8c40b89d113a627044a188bb11a650823dfc075234e07848688073230201548d78363289e01cc03a91a721a246bc02a806f22aa460401294510e42472c41991c9106e47341b1946f235a1c748e387bf0e52008c14d949310321ca43d4949b8ea21b82a49c7b10ec2215c8e2546f83c20a7ca27c081272a08529d6c4351126117a479d1c300fe4eb48dd90d1108620ec8e091cd239651dc2f2895913ae262c479541383c2513a9d6d1af237601548e09413234e4eb48c0943323814eb62f393aca82746bc02a807100da46048aa91bb2382179c868946f239620dc8e6949b000a504c34f88d329261872a4dc5e700f222fc4a1898f11e5526637c94978ec21ecc3c244a588d212929d6c469275951be1b3946ea75b1c8c9d6949586c6515aa22c069288a515a03fc07f21a151cea0780cc8bc31c84a2687e3102e51cc47f45df8bbe18cc2f0548380d2520aa22d44511fd524e4a1898ea92320dc230548f88de12629d6d3ad0951523625388c7819a231c4ad548b8cda06caa44c6430c7a1812489c91311e9521e4eb88ce8d731ae4358948586c6086a4a8c46f00962542a41d43d275a5132a23d44700f951ae27d856ca89b0784a35541ba89a506a9a1c36506c64d0c8e554818eb61dc2a2dc0472549513639484711eda3dac0188039006a46d48b586fd09c2125c24c853d0a5a12cc2e893d2a87311c437e804b09c2125c24c853d005e16a432653ed88d20db4a0c9457275b50e44af539788e21be402584e112a314fc24b44858e36129a03fd1c300fe1212479c69f0c3901fe35c86b50d624eb48e28951239623cc8d3805b272e46bc4218841289a47348e484710e5201fc37988bf117a46d44a1899b09c2274c47e84b30432178c14d881310ca219c8e387b327d94e5e02d8365272d4ec647a89d7116a0202479d45b276246ec8e08081117e22f44a1899b131e24cc48c88f2a8ff05bc0c848f391e608d48d648f38e56079c371946106b608ac3ac829b11e6472441e9453239951f6295864ca76325449d8547ba70602024a8c6e30e4e20cc8e091c90de602048da88bf1286263c4a891bb09c223ca4a8c0810d6225448d3805b274d25468e0883b235e020445f894312c225448dd947980ba129aa31c8190dc14eb635c86b50d621bb437791c9236a20cc420883d08de47048e591af239a020445f88bd1286266c4b089d311fa2464a3b91bb09c2518c8d3805b2759518e39584b30bc6205c1ad946325f951de02e943ca8eb1ac49d7546f8e3e51baa39c94313a5269e4ec89a70d8551c64eb89cca8df017423485e7095225644ae89d7138222d44689420a883009c0604485a3861214a37944091e711c4259937911e551be8e08081117e250c4c7872908e21be43ac84b30bc6186c30e9379239220f434f91cca6f316cc9bc5461873a08d422591ac92a3079c04088bd1336246445b89d912a220dca3093cd28c64732a36c1e100b651ae39093aca8d31d843c2408180fe0004040546788ce00e42435327830e4c9aa31c2350536514c8d6545f88960e72a2ac723275d12168e191c5288212148d3945f235e210c4209454a8bf016c8e0872908e201fc45b88bd13b2266c4a888fd28c60d8c1b291812396180ca2f546383c2086c39091cb106e20cca2a53438c064602242d45b238a47043948471090a4bf411a829b235a1d443ac84b30bc64d0c0008031007201fc8da88bf0932250c2d9898f0c354d0e0409343117a16cc4cd891928a6473441e91c926f316f42e091b526f245aa242d1c103ce1ca4238835b28c646041c08385090a46d427084b302de1d5461054658ac603f2242c039090a02049c7d38f12a112167b68f6b08ce00e424384850b7e02042d9851b22d622f489f81051336011c499802f0736023419083f3035b06b40a3546386b6470402c807f116e22fc45e88b513b2250c4cd89d712a2263c49988cf073a51848e585e90c3a074c0ae54618e5211c4414945f906612cc8e484e1236a517601c942aa8b708dc8d75459837a4552a20d4412385515e0f08723043551568e688572391514e22682daa8a307841b19397a72e01faa27c29f043151068dd9441234e512602e9448a89b46ec9d8d1c100ba472c9d8943ca897257ca1c8218a89301fca23c8bf288b250c4b093a2a88308dc39581e7238246ec02e91af00fe22fc45e89431336258448c943d239651048c08387045608d414d91ad2887112c16d5441a3764704a1fc4690bce1292a1ec4690e3e1794254543b8882507634981c88513507447f427f851209fc1f9460d8c1a23faa1cc99b11f950de36b87b0a86b1b9439f543380e2469c03991bb0e46434426380552765)) (q (ReplayFast.packedGroup 6 0x78445e821a8533038497e429385260f6414c51a78c6a15b28c0c7a70fb145ae088818c845713441155155808608aa868c631131b18d42b448f58e2a23d44c693f292a31c0c4a8493f886e4b0a46dc8db07a6268c49f49598642051247fc94311fd23d60f0846911ea256410d84a906b6178c0c040cb810a032a7b6c4fb0a8d3dae0f082a12715274e3b092908c1b1c5430649b78d164d1a4bcc71527ad234e3b086e091a3010c9ab92e70455233ea2688bda7121cfa0abc6e90e2a4f6203fd0d100fe055c26e91c08933267c15bc9df12f1055e0ab91a700fe1c5c467874082af52cc0ab422b88ce1ba4a1241578932178ca4991ad21a201fca56815700aa016c02c8057234e46048aa81e70e6e180c15b91cb04560d6ca5489d282af52b423891c121a201fc24c8157117a17ec30185ff23961c4ca5e91b52976013c03f8f6d1ed61cfca1a86e30dce47148e485d709364c7ca3e48bda95a01fc39c88bd00ea091a45ec49900fe47048d794ad21a2460446991cb117a1ccc2389493235a233c46887110e2e471c8d382b9105208aa468c07f297a52dc8da48cfa976434245ec07f0e72056e0f3824682af52b4868807f093245aca5388bf128626dc0ab86032949055e24c85e3238243448d7807f22d6529c45a89d7119e22f44cd88fd295a524c8d6918111a652140ad81012396469c1ad815703ce01d49e682b728b112668e09493235a434403f94bf11a250cc8e587132946061c082849900e608cc99391a706b6078402d821b11fe250c4db932a8933528c03f943323961c4c46894bf2382434439c91bb09de0174a1e85e512be2d044cd83b1136a4c9c9ab873f280e005c8da86e309324722a51d4bf292646b48688233234e016c03f90d122d650cc8e587132946529aa19c8d1297e47041bf94c122d650cc99354c1a97e524c8d690d100fe20d411991c9234e1b9c38b805b0e7e4734a5348d1a3024344a5f88d1234e020403f8717117e22f44a1899b136e23f439f941f0dce472c41a91c8a94311a4a5054bf80fe1ce44688246a97b00e4a0a9356a97726d4a5cc99b117a0202468d0d1010201fc46891cb0e26528e45f89432945234e2f488d291a34344040807f0e7252b403a84710e6e12cc27881e7117e250c4db88d1117e250c4db94b6a7df17549f754b780fe1cfca1a86e7238a4724a1387612676471aa56d0d123760174a56808091a70d9c4e9894311a5274e38989d2a96b1c043c0448788ce121aa59d493046646b2a58c1e1043552160f087172909512e0f08485055a512aa57c07103ce0e1c9e654ad917e250c4b0807f26731c5425349d3936e274c99c48d3917e234ca1154ab809e00baa54c943117e0202a51c9b70e812346358874282b70164a5388d102b54cae9ab873f236a1b9c8e483492655524ea4990d129464702a53c03500f9528e03f84dd010222fc4a189b7294652968e587130e81528e4db807f106a4724373874281cb039401754a18bce12a2a49c07f0e720b4c125542d83c250b2a30c7172825023e047864ca8371ba4388873ca80f1b9c9f953df8ec21e029bcc8bf27be1cf28e6d3df117d470e3d7934681074e3c03e407fa1a2470c04191c100fe12d4a4984710e5251848c0807309a646d425986fd108247249bc941b280e016c2f1883b23961f8c3908843239a1d541e383c300ee22fc4a1898f13a6186440988871835518604191c31082472441d91cb0fc6501c39091c103c201942f4836d102e27444e088fb0435056e080815a8ac31584326545388e201cc30184b2a80f020c8e18237234d4d4e33585dca6874d4c1ce513f93a2270447d944c8107020c8d391af292611c403f84b52386434402d913f002e01cc8c083632686472c39091c10bd2134c2f09407236a47248b586fd0933175c24c5343a27e008c00b90d12386524c394847100fe12d47b68f6b2382134c8da86fd0932125c33593430bf217f440d864d09fa1b829a1d49308e244fc00b91c321a201fc8e084d3236a1bf425a8499092e19ac41991c9106e47348d780732302020c8d383631eda3dac27d93430abe1a9432685d122d60d5c0c7832f17fa18545fd534380b607848e3871d043623d44eb892d089e0e7289fd0d10106469c8d791c329261ca4238807f096a3db47b584b30bc64d0c344913f239217848e586030bf220a48e084d3236a1bf49d0916b06ae063c1978bf0a743013c24c84970baa15ba89fd1af0106469ca4991c321a2506c02d8833239624cea2688c591ea275c3dfc8b500ed178602d85e081074704a4991c30e5201fc03a81e7235e4344a0d84d3236a1efc11a85630ab246b48aa805700ee22f445a899b13ae24cc4628083019a0a6c11589cd86b6517a041d49300fe12d48e1872908e201d4259868903ce3db47b58083010a44fa3dfd453239643443df91c3238201fc26991b50dfa524c25a872908e201d42598689235e27341b391810bf64e848e19493235e43443df9453139a0d6c394807503ce038411549cda396471c38c949323861ca403f84b508e201d425985e323921f8c40b89cd13ae24b4a3091c2a8a7470c8e0807f21a2134c8da86fd292601d425a872908e212cc34481e7103620a4370822b0a021eaca1cc0e10ad91efe8e1949300ea506c8d7872903ce20f48e69439046a158c8d6915500ae1efc03b835b117a) (q (ReplayFast.packedGroup 6 0x1bd44a089e710c5558637a81f8aab312d4898857d229e00cca89928900f622dc97c955f2ab2494aaafc6f728c1557694688412451556e41e928caab31384aa09266aaaf13f43b3555386260e32994d3290735544e898805b046a47922bed289046a479438e913100b608ec8e880370afa554c10c82ad22ce154c9339513288d5556a6b88b4aaa744c401b88c4aaa30e4403b5513a262544c25e804b24a515f689892770afa553e26c927e8afb08d48f2913100b608ec8e8803724ee01f445c89730afa49faaa6c8412519552e38e805b281b0ab4a06554989a649faaa3c085055a0332aa2d44f1169550e2708496aa831c6ca9fc05d00664e1aa89d131096a130c25e9512aa7b015c9c28484aa77130439e5539a5d24dc2a98c0612a6154de01e826f26cd54d6021832b03f154ce0328363296154c604294bcaa5f01a438b86e909764f62a96c97b0c5d54ae98c8740aa4b011425d952503f14e3616c938d0e8154a63188608aa4f058c0875525a62a26bc9f953d38b4a4f4aa91c63b0d4d548602286f72a3a0cac4ab88ad03f1547e22581daaa3b16fc2434743898a1d0aa8dc2a305b154662d98144aa2f4c941cf5515a5b621baa89d27724a61bf44e755118bce12fc254550f8dee4d9c9788486aa1b4c6c4cb550b881a11641f0829492bb4f1443548a991522572a84c68928d5541e98a89af0e75541611a9286aa071a24302550186c6531aa7fc12f082653f63379294a9f71bac39f4959808a121c0fc85b312b14e2638b93888a9724941b945458a8a18d42a554f98e4601a415094068907010c24154a58e2a1304253895b26da25cc4d694a4858b0b14398930ea7cb04149f593e4a8b35164a19415582020552a6fd4df26dd528603394a08ec70eac22c4283850602363b1808ca9ef14143c054f584fa241c46448c780c6121415188c6a9e70c4c1a854f18c76190c2b654ef8c82192c2b454ed85461e52a75c5d7093553a63678780811b023413054e78a0a1b1aa72c50712c9538e219845ea6bf14549af4971a5fa25c42bb44838b7e120aa70c43b07e5537e989895ca94750f42f294a2a9bb0f640db548580ca5212a6dc3490bb14e269c49456a9b325cc2bec69d0af9535e9b692fca9ab12d43a054d38d264a8a3a1d2fd26da1d0aa68d2f9299f26bc3a054cda626187a4a9c953299725cc2bc49a38ec2268aa64c9b50e81531e374821aa98b1b9c39f5433807e50caa61c6f3090d52962bc873d0a0a5292a60c6e913bd52fe21c81cca97b0a7c8da54b7837a2ed2a59c40f252952b621981c4a94b1b8c24b54a392ba4c4c30e544586c65112a4ec315021d52560f3802ea92719bc0d94743935a1d063a186b10e81522e3818f6ca563175c958547d89fe024aa3bcf671ed21932a37c691038d518628b9370a8b34b9ca255389a712512aa2bc06128c1514e38b8218a8971ba439e540f8e5e12ca067c219281e033aa19c51726bd50c642787e51099509e0319410a80f501c97e53f1a7e23082a12c0a3005d506634392a2a82f22343565411a5fa1c8c14f940792c223fc10c53f9a6b61a0c8d353f198224fb644b8460a7af1b9439d53cd8d2211049514015919a00529ddcc191782073c5d453b79756075460d53a1907a11829a0c73709654ae639484b2a5270314450498da6b61a0c4c651af88de4e828aac71728213dae02d940c93d71324a0b49df8e2e3daa4ecc7170e81233e38b88ce93af1c6ca2549d580b651ba4e8c8552525273e23791ae938f1314a0349c180ae51822f0c3650bc126ae02d949c9353016ca0946b980ca1ae24d1c46f284d268603493ec933711a4a0c499980d252524cbc1df268107d60ef81f483e7077c0f941f983be07e20d5c1970355120623384808907119c241448988ce12224cac397257107060cc81c0842b078410a44a988d212a210cc1e10431085e0f08216929b13448aa492b929a24aa46ec94d11b9258e4d1896292db268c4d04943934625b249ac943126922fe4a188be9273266c49c48ab933622aa4afc99b12bd25ae4e3896a82072754081491f93aa247a49ec9df1279229e4ef88a692cb27ac4b2492393d6248a4c9c9c113a124ee4e7893a92e7273c4b948e7939e239a460c9d9118122764eb889c8d8726ac361499193521b0a317c9950c5d259e4cb862e92cb26443174963933218ba49ec9930c5d13e64b384f89277258c27c493992ca13e21e9c93b07a5232649e83d2914f24e41e941039192040a00ac8a7002922964528014913b227400a48ab915600529d1c6d70f054e2e0cf948a890b018c24253518cd24eea9a3c06928ad4d162639476a65707949f8531f90a64eda0fbc6f103ed4c5e42893f8a5fb01a49d148a388de228a96cc43125b14b0e237931ea56f11bc9a2410f8346043a3f7c8530fdd09860f4826090ef214443b487b90a221ea43ec85110f906c60cf81b08367067c0d941b9833e06e2106c1e5041912562378494893711bc24d476790aa1d9a259c47109650c7e0f5831e8b6311d42d841c78342071a0e6c1a1039907160d081c4a397102495b449788de125a249c46f0925470e34791c2a3931ccca2951c790a24d428e2c07525f947062379316a3770ab48dac1e128e608628d7c533092d46b61f383e10715128e38a84692862128a468c15f005d22f626888d08d671acc3ca421b8e2e) (ReplayFast.packedGroup 6 0x47422bec70b2ad50e060a191e5226200d48b38057118a515a16bd131047a474401a916700ae0af4aa642c3a5fa499a15ec6f5066201dc47581f882874e9c94382d7057a4e9c943913122ce541490780570702474401b857d116e22e497c88e70586468ca1f955b24a60c8419586f722fa5524a20814292b31bdc4ac42c3870247448b382750e62541490793a7250e556c195917d020a01c4898803700ae15f445b93152a8a4a3445d9325057a20f4947949f06b64c3c986818105861a349514381a74e08c494342bda74e4a1c8b39505241e0af48d1838124a608dc914955d287f44c437e8057006e556c195857d065a45f445a928d0bae013c9b6927f291e12d4270943f24cd0e069d392872262459c02b8381251a0b5c89880390afa22dc98a95452ab90e069d3928722ce54149078841245208c48e8955b226200e48b380572a0a483c9d39287289e01e445b93150462474437b95370702453aa20c1a7037a112c0eb4381a74e4a1c1c086f72ab90e0619091310072459c02b93a7250e513c03c88b911ce22dc98a92f9090e4dc42d9850524fe54748be8047046247449b38263070251040a35549a26200e42d99549090d0e06a82920f274e4a1c15e91a322ce069c0de81d708960b5e11b9228857b4e9c943913122ce541490782750e62079c02b90a5214601c411b922907024c3c118829b05860af48e8803700ee22dc45c92f9262a245caa2928d0df6556c190832b22fa041493f844b05ae07c4137914f2aea494c26984870b6606b41f987e98fd20c7aabac04708de175c017849b0156051aaadd131006e015c03b88b7262a551494688bb264a20f4947947d889a0e7a1c0d3a7250e08dc914916706b60e04aae913100ae00dc03b945f91761d96992839a87030e041c293a7250e08dc914957504ea1cc485290a328be0fcc15e87650f6208c434791d110f60cb4aad545f82c20d6c8989505241e4e9c943916700ae51f4929803900ee22ec992823728be48a2a3ec3d906424e9c9438237245201c40f3846f0dfa08c48e8832d06564a348be804f0bae06b4017947d093506b602381acaadf260c2f853a7a74e55bc933557f809612529d3d13109921c548b38057274e4a22abad1312aea55bc93384c92afd55beab7957fa9924a22ab7c2752ade44c2abec6eb2a6d55ee3858051093555e6a64807aaaeb1d549435567922e0b62130c76504c15416a82827522ce44c4ab3957509b6132493b95778aa2499aabad13100ae08b48e89573806e01eaab8c03900f9559e13a913122ce015cab39267299255be26d956d8aa249daa64c3912991559e45a936d2262132499c531b8dd61c4498d9536a6f34de4aa7c03300ae01ea13ac2752ace4a26040913084eb559c94482752a9e4a1aab5c051291d55a601987112ac55596ab29130aacf44c413a92872acb137493f5563a6f201f2ab0c50526e1553e1c889b52675516e1569452a7b3137c2ad47bf8e224f622ffc6f72a390b6e37e84e50ab509d689882db24ce17fc94482db24ce09d490787bf29f247923dfd28905b6499c38d913104624ea48e845d3809e4ac22adc04b139d0b6e3df8275241e44c42a9927705b6000402c805b2346479493f84d9010222dc2ad92f9262a494caae855324ee44c493f84d903ce01bc238955f0ba6453c8be808b28b50b6e3df855324ee44c4aa7928904ea483c89882db22fa00d403b88b5255e46ec8f288b7262a1efc2ad92530ba6557611891d08ba744c401a86f703f254d4198955c8ab722e44b988b7262a154c93b806f214a428c37e84e12572156c2bc8505256e4704aa193d323a2012c2e9914f251a1bd4a9b42db8f7e154c93b806f22624294851955905b600c401b803900664744929914f0dfe1384a4791c12572175429693d2aab3553c89842db84ea483c94487bf0aa649dc0378471226201ec45b88b511724be4957891712e646ec8f281e72ab2453c045804705b600bc08291a2aab35564026804f23a2557c92955598af2141428b9253285b1bf4aa142db82964a2413a920f237647940f387bf0aa649dc037872908e2022c02382db261e00bc1188109063208dca16838d07aa0f8414885790a0a0302a16d0a5214606bc2b0c55b0ac146ee38e942c85b709d4907829b05b6112c228922910864a3a3dfc275241e4a248989167237648a43df92af2a9608dc8f254438af225cc45c47bfa37648a4a21913100ae1efaa27d5492261510e8988037047a47428ddd13104ea483c94491bb229e510c0188003006e00e48e892530dfe49fca2788b5010212d426c89cf24ed513e89882a300ae513aaa5c71d135155161969560a88709d49079289054644c402b857d1172245ca215513907a4a3a8ddd13104ea483c94482a300ae00cc04295450afb01dc8984275a512544c2be914f046a479438e82752a96459c04291baaa9744c4aa592670aa6553c93b554ba26217fe263927e84eb4a2411a91e5226215f48a780332a2609d493b82ab22ce154c2ff9266a81b14149c3c6f726e117fe944871d270e44c2155c71d0066503213ad289046a479438e823f245208ec8e891310afa453c01995132142429485195592a9654fc03d945122ce499c45b88b5234601bc97c9315255e4ae4aaf8219296217fc2fd855b24a60a9c155835d0c9a1bf432791af22fa0cac0f981f904ea)))) (q (q (ReplayFast.packedGroup 6 0x9d489890a5214615942ae82d7006200dc01c803523a2494c8be86ff27de523a16bd14f04ea027c2b192672262155c93b84c305ae01ea8a7c275013e42842b192672262155c93b84c30aba159416b861d214a428c45b88b525f24c549b692fd094e479435881e700da08d41188237241e47449149537006e55149b381f9229e4a34131832b011645f402392b124a64dc428280c1035e4b243268109005d459e3918218a1431d6430e48c9a72254da43ac6b104310b5e13a809f05ae44c230ec09f04ea44c430e82d780ba0b5a30ec09f04ea0b5c9438715226213242539131250e13244b088bf251117ee03682c48bab1bac01b88b7116a4c54957899703f2514c1c0c3ff049e0e02224c4c90e2a4ea21e9c037272255f21c0c71700b6514ca58830908460acc48888c886c31c5ca7d42d78ac6499a161c039010650aa115c035294e4e3c11541ad8b8a530a0a1c03913d5040e38b873e813f1754898916700ae0b5c929803900f60e444da8143013e512c943409fa262459c02b85d505ae494c01c807b013e22dc97c81028287027c2ea913122ce015c16b9253007201ec45b92f90286479438b9287020744c401c8841289d027e0a1809f06b606b41c7409f813e468c082814b24521754898916700ae0b5c929803900f622dc97c814323ca49fca15928d07a617ecaa48875035a0d841ae81030baa44c48b3805705ae494c01c807b1172239c45b92f928564a341e9809f020a55242fd88750286479445d9313116a4abc391821324ce0e0403992770d3a076430e81bb0bc60612081c14323ca0b5c92985d52262459c02b803900f60e444da82bb250e22dc97c942b251a0f4c24385b51172239c45a92af08ce027c08881e12142086415281030d3e544a081c1d903b60314224810285771c5c9ab41ad813e1754898916700ae0b5c929803900f622dc97c927f28564a341e995490bf6041415d88b526da4abc0a191e5214a428c9a3926708e201cc1618047035a051c9699424a3470644914814323ca468c1b182bb22ce0714a5b42bba452459c0a191e5251e4de415d91a306c606f4a378bb4a6f344c494785d522ce015c16b9253007201ec45d9313116a4abc04f814323ca0d6c1c78439268e0414933807302fa49fc2f193790c394a3e0c882bba74e48a42ea913122ce015c16b9253007201ec45c88e7116e4be404f814323ca041493f942b251a0f4c2fd954926f221d40ed81d9089e06ec94782bb06b6531c41e928690eb027c0d3943f028d0aee13a81db2a3e113c907928f057621d29bcd13105ae494c01c85d522ce015c03d88b526da050c9bc91e4a89f4a34a15927e8bf70f4c2ea913122ce015c16b9253007201ec45b9315013e0c842fd543fa2620b5c92980390baa459c02b807b116e4be49b89315013e013402391d1229e026c9b353a78baa44c48b3805705ae494c01c807b116a4abc0a191e505fe483c07e829f07010b0e16180f6a6f31a74161927687a71754898916700ae0b5c929803900f622d4957814323ca1ac437b86e928264744943823b241d040e1e98103114117ee0fc834f23a10b0e13a85510585175613a913105ae494c25e9267099e55b216bc2d724fd0aa637580370e2e015c45b88b5262a4abc4cb81f91382514ca58830907fe0a94154855991e6240c13d42d785ae453c2ea928705b649dcaac85588bab44c426e8559a512050c8f2913122ce015c45a8391255e26d42fd92870e2e13744e085592962483c9d385d5245117ee45a936d05ae453c04f804f0286479413a90a521461bf416d92772ab24bf493384e12a86523c296855f27dd15661c889b502864794898871709ba1cfa16bc09f009e050c8f2916722620b5c94387170ab24ac494686e724fe13749bc45598286479489882d7250e1c5c8b384b52a9e22d4957805729620e444da85d50ab248a22eac14323ca1c5c04f804f06c6468c39f81050dc61bac37391d1251a0d3c2eb820d2af64a5c0a3455982864794898916705ae4a1c38b954f116a4abc4d4943f241d0b5e89880330286479493f82d724ce1c8c29ec4c7275d0b5e37e809f009e550c27d809f0dfa013c270948f0baa550c13a809502ab15442a3409f82864794898916700ae09d485290a322fa00d416b922900ee22dc45a88bb02aa4be4a1093252346027c35887230e2e499c943807324fe4a4c92986fd09c2503c2a8855f0ab217ec326853d229e03e404280cd042608ec1cd832b23a114f6025853d092d4a4e01a84d32a39027e0a191e522620b5c914917d006a459c02b8077116a4abca09920f013e4a1c45b931504764744aa2928d293e20f4227928e813f44c48b3917d05ae48a40a191e500ae00d403b88b5255e52c4a09920f116e4c549ac91d12526494c04f927709b65322a20c8f313b6217204fc70b00a244c401a805700ee22ec99288b711962304079914f0352021404e809f04c61414a20849b072e513a949d13122fa00d48b3805700ee0e444da950490eb21d42214155916a521c95788b703c254cc1b181010d7e08549498154aa0b1354a25544180a25104995549f91764c94195839ea89f16cc090544186420e7a0f9c32b03e50e060a191e52262459c02b827504321c8cabb42d7a2fa0b5c9438381241e050c8f28717226200d48b380572aca01eca1fc391136a1cfc9d3c6eb0472) (ReplayFast.packedGroup 6 0x57a4af683c12bde57ac71582ff086a1162af7d5e92bda07441e08199085a4fb497183ff1942365417f81b5049e1d8c7108ddf0caa4f449b155ed83a2103c65095eb912e49daaf4c3c127da389a971c43125c5579e258878aabcb10bc1e295e4ab870f14ae155e591321172af1c40b076e11722e5c5cb13c157860b7838cabbf10b433f886eabbb140c04955db88620bb422c55d9825e06c2aebc8992ae9346e2188d1aa86f101494687f711ba279c68b46d18da250daaeac66906b1574eae58c20aba323cc4818278ab9f0ee422e52678786499aae6c82310f5572e44b83050d5d572619381aa91235724448458d8cd21632448cd19112234149f6c30527d9572644883c31a094b7668b92dd0355571e08881b0ab8b161407d55c3881e1172ae0c8b1035556fe1808460a5ab02d497a42ef88620bbc22f52bd893a15c268dc2ed25a9345e3b7865f10c5344e32f85269897164407e4a83879e099419a489191223462540c3090fee4b82448c8911a2e07546258bb90a1a344c95e832115020f1c1818755032209240c9824b295e04b4106870910952a065dc88911a2e07546258a8315020bc49808bb91122345c0ea8c4b15062a0405180ad05e20f1c3aa819103260924082821f005d344e4488d1703aa312c2868ccb07f218c431a864f0cde344c3b7888910c2278c4f389071296346c66f95bd8b2250e2980c3c7032203d40c9810500d6034c98055bb91161e9499e4d1b87f2093c16a937504f20e540f683031a3550e63d39438ab7309ec13e82d303da56de1e38d1b8eaa092a68ac1110b91224668a88851a36224468c4d158a1a332c1ac86671a2619a4625809b0cca34543278bb907f2149c4f288b1251a06ac67781112b6b0eec0c955b3ab123082ad8c6692b5b223434295b08b9725ec2e5559f8a06567aac1c22727cd54de45586c2a7971dec3ba86e09c531084436450d9c52143417e8d189c5338a42868d192796345c0ea8c4b2a3f02cca9b53cb8a1a562468c45958b2a4f2a3b1c42f0ec5530e07082c69c5314346828e2917714eb644b951ea6c7100c3fb885ea2930ea422c4e29878a0bcc23088971a3132360fd831506a1247617d93ac8a1b4d8ca618e29182256b420a9297261237bc6f895b31bea560c6d58c8d24a202cc31a81b1025a048c45187f7080619e432c8199032224746f986110b46172c4bb897b12ca2784431850d0a22452248ec403162a2c440a5816d02de00bc9da8dcd0126109418480c30382238448e89dd0672218c0f68769052d56cead686692ab222546fb55b18b1e1aaaad7c7a310f956b6ad38c9eab57165433386a6ab4b02bcad255a9910255d2ad3d5891bed38a60e78e2926c6568464f55a5814a00baad1c88d2ae95686ac48ca0ab3f0354049559d85ea07ec12055998a0e171aacbc703291d56064b189e49c53530c9b1949f1c5150fe967885ea3db22cc4bf4e29a52e10540e9841f039e06645a39581183e38640db81b1261218c431b864f022204bc09681231146387c1fe8dbb0fee47b442f89db13c2237c4f4890d123e566422583971bba0bd407a80c31c5223cc19c824d287d38a620a819f079e0c1cacb83f3086e10ec6c98e29055e19fc436820f0382201cacdc14b071d56661fe885f13ce252c4f0891f25c20cec2298307061207b41698ddd051e565e1f093b502d608841c451ed9c3e36ec3fb8881110a113c2288e291c4e0bf48f991eb228a145c28d91ed23e21dec3db88050fca21daa61d59703a6530c1e38c1ea9874d8c1e3949f2985565e9b183c71821494e929851ca7834f044365589912a5622acac0b701fd564e09b85dcab07104464f812f2b0522464489588991b044408b8c8d2b231054ac152e188064b8442f558f8f4a10fc164806d0599527e20a949eab1b16a4087558b81b20b1aac4c59f0d59527e3349250993f527c64681d3193d2d1e58a81d3168d56163349558aadb04bc1aa556b83f60d4a958c40d05c24ac29f8c5a50c0d4d8e9f8956b27e255b42068881078a225c71382f903a2116465083e1085e06d40598295051e377c71081b10ed207b4088812f1b7a0c2420187f72b0a4d8aac3c4af0dc156164f0891f0671560e05981b0ab0302cc64f5577878a1182abac58f0d5955b69f888992ad70f14ab2c2f308c1557609b8354aab719941ac55598d061aa29f8d3f11841553644b845eaa9327944b686a2a7e30bec22283c327e154de2c880feaa3f0ee42305513886a223c22f550580e64c32a61cba31822073c5dc54b78d0e4acaa4fc1d1039e37d2a27d3f504f10eb621783ad08b94a1e21e9286a87f07b414752e1a5c20cda9d4c3e705214e9e09e929490e32614438538f92c627ca9bcc97b0b8d4ca617692b18862117a952c43105994a76408886ca51f0c24479528d87fe196404d9289822e06aa943c0dd283149fe33286a8a4ef0f04933c2ff08c126164c289f2a4a7250c4f25251816606da914c28f04b61e02907c42f07424a728f2ccd5013631528e8c21d058d460e33481b6a1b710bc1d5845ca187460c86d806900ce430a86dd18321b60194863518380b2016c02e9182a35f016c263872300fa4e0c25451a38dee54da8bed545065a4ca28a7c6fb0dfa4942898c05700ed4296a9a90a191d6020230ec0452a8a4bc4a1542d78dfa46ba13ac06b2549027e850861d013e)) (q (ReplayFast.packedGroup 6 0x69459c827302aa2a8c017846f0a92588e55c851b1f260a7c76d4b399d4e3a6c751829f04e22a8a0aac3db07da0a54b1d827302aa09cc2c88ac082ab0f6c1f682952c76227cb1786cd0c96190431c85470ad22ae40aa963e913f58ec1ed83ed052a58bc32586390aae151c2b185570346069459c8273157258fc28c846f26463e6c81d802f00fe1c8c03486cd03ee125c47484b5113d2ce62ab81a3034a2ce47518271157258fc237802f0dbe1b3436a86db1582588c24b4b398ac63ad42ab8eb9034606940f29323005e3ac4b1f84b716be2ce43ab84ea9573068c0d28ab7157200bab1fd63f0a321454758563f9d72146c80c563b87b60fb414a962f034606947d4963b005e0794366963f204e055482487231d8607947bb803d0d9a590c24b84b5275e3a12b21c64b0c7259062c2854682ab192c31c964102aa125ab20c4e1048958fe1ed83ed052a3ea40f28f771d8609bc325863908ee468c2a488e9156e4abc28b90612c7b58f42a89048ac7b1c8c034963cac770f6c1f682952c5e58ec761563da826155c775563b9f5211c4824872308de409c01f8e852c7312f49d7562f834606940f3802f08de11c4b178ec3204e412401f96311eee08c474290892c6f1354b1ac715275d58c623790270dee00fc23890491d0a12f4b18563380ba01eab17c6390c9611bc2a48471156a09c43788ab92c5e3ac475a80452c663afc38a84bb2a1958ce31c864b08de15241388ab92c5e3ac428a96331d7158be138846f007a146c28c90192c5e408cb19c7bd158958c602e88c8ac5f09c4238846f202a1bc438a962daa0e265a55ac47108de58b41398ab90a36146480c8f63202a08c4737902309922ad42ce8ac4ac5b3ac475a8ea30dde08c472781431d7d58ae38a9562ac533b1c76186e507b60fb414a8eab03460f8c0d28ea705920a8455182711d460794991802f1d6211c475a80690976277a551c1a3034a2a8c550802eac4f09c47515625834a068c9918eb10062393c26a873d136a0e4403e913100ba3a6c2a98eb491531794454943cac471d5c12281e5005e081437056218ee61de4370561f88ea11c4303561d8e061c042ec41798d1a20a40bc8608ac3707a40f382c6ac3305cc0bb802eac2f19dc0cb8657127958561a795aeac270974166561188de11cc2a0560f88721a340bc81c8ac1b19d433b8e10ac0b10e40b381c4ac031a340b481c6ab6f1a340b481c8ab6710e40ba81c4ab4302ec0dc558b8c8618f4304529985d64a62a34c58328d54fb633b86791a214b1e3db9468a5330874165518381b612c42b54891882602548c14339a7da224419c850d2b66307a70fd2990e79327e17480fc8a1b074c6084339a7da224428695a106712d1e18195b686d7036407e433986d6074c64f8b470672389a70cc8230876364e347887a9ac304bc1ab433983a635841fc8def012a02d470c8e1f0ede345c4f189071b56364c19c8dbb8c6218d4ade433983a6025405180ad1c3e02d470c92c7252a0ce40978dbaa58f074c04a80b51c32387c3b783f91a2e278c4838dab1b2637761ea83d91b9936ae1fc82d52c012d0e1ec83d5043e562a19cc3f91a2e278c48389e1123e1dbc5a192950222048c19c802f03da0c0c6d58ddd072e4b1a70fc1d32c0a387cb05c13125d958160e987f71b76580e09795b49bdf1644adc436b993e0dac6f780b51bee57662cb95b9860603fa6a7c58526b90dae6a784070ede0daaad7c709041937ce3aa884c9b570ebc1108240867309f41e783388c5b18b428385c896231a2425885708b6b10fc293c8210d1621ea1b5cdf51a9e327c5a3836b1bee2c4417885270ae60b3e07080fc85970b3c1f082ca8a4f194c33c81990b6a149c440888325fe37e22dac65313b6278c4b2896b0a3a148c04a8d851be216d4ad38881110637e43d2843f0b4621f43458df29b0b04c49c54b119b0a194c33c85911622149c68b96032b5e18d41ea9295036a04bc6f887f71b552c462c8824f08522c440cc89db11be259447985a1060e0c0c07e80ff0186036c06a80ad038200bc0a58123021d56be44088832c0637e431e95aea873104caec436b993e13cc1b58df102624e2c04a81b507b20f546fa8d4f1bee194c2c896030a4e278c48395b91b0a373607087a705e20b321b5c62d09e637d432986791a9e327c5a396051bee1644b01852713b627844f1897b120e0dac6f986112b4e171c2e4850b0fe21fdc0888dab077e104c1ab929503da18c413e9439049e36121b5c9e911be164458881990d1250e46c28429049e23ccb048df92bbe21b43c688070ada159c061806f01aa07040a5836b0c1237342d683b3005e04b40c656099116208498b56059bea19e46a796051bed581e41091c2ac0b143c28384f30ca61644b0185272b4e278c30889071be61a24a1c8d852b73093cadc56039102220c6fc868f0f464c5c2b3856d103e208403784b2ab4f194caa48526ab434fb444895a72b415806127827aab4f073cad355ff8f4a57d2ad0d5d52b4157f6403887aabf704c42ed55f9843a46b4164555991025562afbc16d032157d621f887cabe719a495d55ef93de21b2af4c0b50365574e17480ef05994fb628688912ba60f04af493ed1ac557a61e095e927da57bc1e08e271b7a074465095f1825e064aaf4d5e92bdf226493b55e9abd257b64409276abd3) (q (ReplayFast.packedGroup 6 0x18e432390770bb6120c2df851720c2138c6af809b19352ae68d188f10722020489884bd099e2ae20f9c03100a2013cb138f771d0a3c5c0f98ac5958a41da567c05900ed2b160409131098e136455cceeb20922ad62a9906083e73b0c45b931526ce55f40f986f52112400c420909c955f0eec1a84a4b810a0282004c00913a303fc2ab80f4937b017437284c92c5526e62b180f89233136c2b19044922b245481d84d92081245626184c720b1244e31c8647022e176c6b2489f8fee045c78f482d809e177495b448981064dc216ec9bd12aa4dc2004c2dd053605540048e890912393a415d3151229122613982d9122a26e498a89c503ee39bc0288e5e80130fb41f182dd059a0a6c0aa80310012589c24486f126ce1f86ab388ec80130fb41f182dd059a055402681a503464c8c14d803100121f84415827305b2554448c482b9d6212f441547e1834a068c99187e100f500260d281a32646002404087e1916e22e497c891705b209cc7588e9d0dde4a4c75e400980ba002441587e120564134267855320c920ae7588eb5099e154c75c47e184e60b6448a89b91182271405090150aa658fa244c0310c96190431c86472c4e3a8c16c8915123223041c880770012017405094770a32154c03f42dd82aa0f6c1f682950912589c44f882b1cbe0b744898f5485bb122441587e11cbe0f6c1f6829502aa227cb138031105a4c3c4e882371ebe292c45c891708960b72525c0812c4e00c432586410c72191c25a913100ee3b4c02e805928ee3ca42a9934102de151c03f851917a127460188e5f04963dcc1bd8f2900b201dc38886e50eb6192c32086390c8e22dc45c83911372245c4da87712a361cf428c8ed3099201fc2a99476905b1c3c39b872b1ece3dcc02e86e50992558a415c6f10fc20f6c1f6829502aa122444f875b2c4e067c0fb88ed124227143b88519105a39bc73b804f1056395a416c7e107b60fb414a81550912227c3ad96270de207dc47689210ee2146448b89c511e20b6416e82a1149620b4557963e905b589c0aa8031003600741ed83ed052a192c320804f156a159c8e2882d13a212d4270931b20b927461c8934117b205bc03b80591e7920b639b8f0b0c721904325864713a20f6c1f183e90fb208dc37e875725723fe41a886e1065620b4af08bc8956b0f6c1f68295155f16440cf8c650342073c66a4a4b833e3e4c7cd804f1df620ae2c881a918c91f861ed83ed052a0554244889f2c4e18e4320864b0c8e27440188ea31c9e1bc49b388e9255e1f84753805b23751f863ad8ea30de200c49b388ed12421dc498a89af11e20e4447481df003600741ed83e914963afc3958237261e3ab44158eb12c7e119c55789a50fc21b8437d874f1d920d4c1968d46955f1c6c75a855322623a6a415cead1d46077c00d801d07b60fa402786fd1d3a0d44370832b0fc22a9c69c89a50e321e44766882b1a91292e388873d09ba3af244fd6271ef61bc476380310c9618e40fb88ed11e2230c1c889551496013c7448f1b1546151c8328519113d2a8e32586410c72191c89880771de201742a9904c913f067c44f4a4b9d8e00c4325863903421524815851b1a7a33349b88e890c96190431c8647097a133c050904d20ca03142a98ef0891305541ed83ed052a192c0d1819f0c720694991804d0a9212248158ec71e36146c139889f83523172244c6390c9606940d193230a9205541ed83ed052a01340d281a3264600c4100889f04e612247378a4b1f26244e150871d00b60b644898218949706940d193230462408c3888931148f52eca1a493189ba407a244c273033e146c37789c51a7a31746a289bd054225549b88489022e3bec72b823109aa3c4a44fc75b034a068c99180311d62393c377889f1d4e08c475f84d50e225894a1a8eb9135e4be49af489f85421c7402d8931043105561ed83ed052a192c0d183e30c7206940aa8aa303ca07b4991889f005e15242388a47149609cc55a8ec71d623ad4753962905920a8475f8ad90eae393c25e8ace949711c431c864b0a920fb40cf83e31d86426c8139049155e0b247d482a115a2026c5254aaf8e3600fc1188e85211212f4538c05d00f64734a254a4787b60fb414a8aa3034a068c0f2802f0d9608340cf83e3034229c4523929f039e2aba551c15507b60fb414a81a307c60694b1196432c4e2ae455182c903ce00bc237963b1d8658c47bb4aa3ac4e2ae40d181a515465904562909b1eee0a847d481e72c6200ba562caa31572192c0d18641034a146456290650ace0a8423894951f352b160d181a50b222b14560802eac832a8c0d181a51d863b1c1508ea703ce00bc237963b958a1644b1f5627ac76589c761563b84de09cc7bb562fac5e0a8c14f8facac5f192c32086390c8e3b5c1508ef0ac470f6c1f682950c9618e47ec96231d5505561ed83ed052a192c31c81551fb23aac44f9623ac823d6c13b81a3034a2ae428c851b1f963f04237802f03ce1b3424b84e50489227e7558fd9034606940f29323005e3f04238851b0dde00fc7e2889f16734dc44ab8e67117e58ca44fc4bd1ccd05561ed83ed052a192c0d183e30c720694b17963b113e0b1c0aa81e5264600bc2a4847116723a9c74d8eb11d6a0184a0884bd1c9d2ce61399623154505561f183db07da0a54b17889f058e58ec32581a30c72) (ReplayFast.packedGroup 6 0x23c41c88aa29057154c7b78ee304de55f4415951a9263192c32086390c8e51dc498904c93f71e140298e4f1d12397c498c7110dd6541cabe47858226014c1f681a307c6069499187851c9e3a2473784bb1ce6154c72982cd054606940d181e508e200bc0cf859118ea07f469f809b0b0a36623c2c1a503464c8c162c4d512610aee45b8076822751649ef82bb1c360b1475e8033034a068c99180090e0a0794538819f0ec23dac85084670dd2155c2a88edd010a015caa788b725f2230424393710b6614143c2826303fa07ec04e802f028e3c1c089811713f622827b5d3df0576525475e4f398e063daa162c05327be0aec75e8f39058a536c7b74f3988923dba70dc2bb1d7a192c31c81a503463ce4991854314e20aec39c9059203e13c428b8e1a9e73014c9ef82bb292a0b14a6d82bb1edd29c602993df0576523475e80332a5629c4b1a82c58e72192c32086390c8e51dc1e9931b00b6015c02c904d1f2e3b7479c82c506f6092a538c033034606949918a712c6a4052538c03329ce40ec38a8a70aa574f7c02982bb291a3af40d181a520b2536c7b79323203e539e55a9432a9b70f4c98d805720f6158c77154978dae1e22a4ac0332c69523600487b728b3014c9ef82bb0346069475e907b0e224c6c7b79323203e52eca2553df857639f29afc64b0c82159a8e6c06913bd42ae2c58338918f02144634f3180c6523215dc0530346069415d8fb31c9e39bc9918f311cbd42862a890149f6753240404f6b8a624b1a798d52b2af90aee15d80529a8b3514398872d1f65351685587351f59253602e84a891a7154473942bb8dd2068c0cf82bb0e7e22f44d789b525f24c541c880811c9e395c01f91a3090e50ac72f85b31d1a01341a781468577533c38b87150346069497c9315129a1d044da83910102393c7398e631cae468c0f38e5f009a11c401740678ec24e62029c0091d56014c7ea8fd100ce3ef4733803309ba020445b839125f24c544da82bb08de11c47e08fc50e2a4d5a15dcd451f821ba4a1582bb26ae357c7f08f8d0e1e1c447f387010fca079c4698fdc9a8b068c0d293231a8a3d6c01786eb03ce1cfc38b8f8c9e5307940f382429e3f162c07f4e9d88de11c42764d65895a0ce2033c3c71fa2014c7ea800903460684033817d02f60d6c1bd837f1f1a3c7c74e8d650436016c7334f1f8c8e068478f94030671019e7e881a3034a019c798846f1e5200bc0f38f8c9e63068c31c8647034a3f047988eff0bb616fc5148a25005d3cc60d1819f0c72191c0a094db027d3ca6029820f0346069499182449e3f12d426884d71d373f047e58d3d8e0634f2033cfd100a63f540338f8d1d363a7626e8e669d371c5c6b2873f136a0e440408e6680cf019c7e28fd500623cc432086471cce137474d8fc11d3a18249a08ef18b1613c274ec081116e4be4a1588351fc13a6e02c84dd1aca00c4028804f1eb63bfca5388b707224c544da81f906623f846af88351fcd019e0188f311faa1c5426294a100ce258445f80791ccd359637486eb1f8201447ad4d5f8e261cfa6a4c207051d3516028804f1eb64d6477f4d3d8a62125a59cc4cd28b1014e75580090c96068c31c81a500a634f4017846f1f822ce47e585430a2e3f4436c86f91a8a1f1c3c04d459f96190431c8fed0d4a1a6c5ac4b399d5606940d180531a7a00bc2378fc1007e11c47e286d900121be41f683db0f923f4425c8d45051e3d6c3c286f70a0a2ce26a2c4711f8a11bc7e08fd1007e12e41188f8d1cce01a464dcc9b00f934f600481e507b60fb414786db0df21d543c14d39951e073c5924c9b89a622dc45a92f926da51749a28fe110663f9a367c7b327bd0556367878880a7399c029872500121be400d801d0ec21b843d98fd102aa3f042698c9b0aa23f14040805d09a622dc45a92f926da5174a1e8fe10fca3f9a64dcfd11f823aac7e5936b1a72326a029cfd102aa3f047558e6709a6014c7e585171a723bfc55a84829a73134c018804d1eb62ad4aaf405382aa3f047e88e6709a600c400483ed07b61f24029804d051e3d6c37b8081116e4be4a73937080a705547e08fd11cce134c7ee80311dfe014c04088b725f24a4c35882311f1a3dacb1c82ad1f8a154c76c4c9b80a607f43c2415580123aac1f683db00a20a3c0aa4ac58e46130c9d74155958a05525e8c5e5235d2b1673386f9096a12342708fc52a82525c7ee41559cce05543e489138a621b1a0aacfd11f961364115400982aa00247ec8eab12263f0473380511eb600c47e88ac5098e13647e28fcb0aa63b6402b81f715b323ac03b4ac59cce01447ad8ab9a14207da489c0091d563f640aa86ef122609dc7ad804d1cce3bfc7e884d325262ad6a548956922718e432584770a9200247558fd90a3605541ed83ed052a2ad4026891304023512489ceff033e317423b8912956b00247558fd902aa00c47338f5b0a361bbc0fb88f112aa4dc40f9c4d31fa1002600481f31d0908ae0d0833883e700241ed83ed052a05540f990271d8600c455c8f77009a2b1484484d5045658dc824856321361c44a2c8ab4845700241ed83ed052a05540f9902700623b0c55c8f77009a2b1484484d51e2e3bac02b822b20ed2b168138ac515a3134c83b4ac5a04e2ae47bb8ac5116e22d497c936d15a2412497e82311f512b4678b9027033e))))) (q (q (q (ReplayFast.packedGroup 6 0x16e41938117022a228404480fd05a6156413d81bf1206076434c8964958b1bdc02285d5a7224d9a1b0c1131d860d840768fd886c30f4c0898ec30ae6192c1f681a307b6067c31c81a505a60a442ea8e85158a01bc8da80c1005e15040f38fa91aca016c1e98f77006e068419c807b09c20e4484489b506c146d61e98f7702263b0c742804b008e409c78b84cf0dee020445b92f91afb4a4c83b4ac587a63ddc0898ec30ae60fb41ed82d305223a142ea81a3034a068482484c306722b147d481e700da00bc0258047204e13ac78b86f7214a08dc8014ac587a63ddc7428037158917560cf8639034a0074b0880c087a7044c76181a3034a079402483d31f524d842ea9323005e409c23890491d0a227601c94548bab4d841e98fa90baa4124a248e848bab01549b083d31f52044c76180490ae6192c0cf8639034a01bc0398e851dd63d1c2ea90270a8200e406082851fb20a7c9c4807b211222d49578219042a1c841b190a31076400a2eac07300de3a1402a8eeb1e8e4d841e98fa902263b0c02485d521121c5ca28900304723f6414f89c111f223f448b839105b201ec131803526560d1478b45d59e8e3bac7d483ed07c60fa4270823b047a3f64163900307120a7c1b18d7c87a73a141e981a3034a130c2679049204e01d499143d38ae6192c320936502263b0c0d280490ae6068c99181e5005e11c40d08339046213aa089c095113a3bac089936107a63ea4036822d00110f4e0898e85113a3bac2b9809507a642242ea823b0011175602d820f00de01ac11e961487a73a14019805b00f622dc97c8113113a3bac2b9864b0c7202542a381a3034a1ce4a1990272646470403784ee82273a14019889d032a3ddc089908909b61bac8da8fa900b655a403d83d30ba946d67bb8e850226422426d889d1dd602540d181a503ce01b400482332006020445b92f9262a50cc9ac90271e2e11bca554113913a3bac04a81131f5208d4036805282273ddc0899027236a4d866b28e84a36b3a1402d8033034201ec45a936d0672138497e904882273a1401984cf0226557c7ec8957046a22fc7d4914f80b601ea44ece85018615cc32580950c8222748a7936100a5453e8a79003113a00cc0d1819f1aca08b411a954f1eee422445b86eb25f24c540fc955f2a8a4d641909027213a3c5c02785d7028d453e119889d9aca553c9ca808500ae3ea444e8f4703c200ccaa788b7116a0e4497c931526da03244da92fd053e41247ec91b52962502435f87212112228404f810110763c5c801914f04763dda8a7c5730c9618e404a85472abe5514813914f009e550a8dac36304260db4801809f1076422411c94fb1eed22767d4803300ae3594aa788b7116a4be49b692fd209246d495794b106b622728dac6b10e2e1c8484490a323921384a3090269acb136483b489d916a4db40d181a125fa41240398d6503090536156871d236903260f09421255e086410a80c90d7e053444e491989862462b14c1d11a0d41967e5906523763e6ab13c66308122182b12cfd509923f123f0c7e12af9588e2619540ac2b3ea47a390492006418439184c328a124de15089372375559e029956701b6394a00ac015023d57868e085310529559e06180f4aa572084302551b8bce46baa73c44d1629536e25d8715289552f61d9816f2141525632586410c72191c75a826f28ed52367aa829f1da5516636d8788a6bf12749af544381c203e29efd44300f54e161188f96a63700cc03d4113899e044a963d2c7203e133c82c52c789a6136480c50a190520e32820c07b272a46ea029c05301fd35de7cd84cf1f2514f602d88c52375044e8d192f12abd014e029855301e9014e0898d77208a044c6bb8e8100a6423438d8ebf006614f48384f6b9d4e3eb47cb88c71dad35de0d281a307b60fb46bb828f03ca00243e486f90b0a07f401786d90f013ac601980391d613a8e6ab8c5b03a23322727c71b275d386e03094bc9aef00243e48ae98b0a1b1a52cce6b07b60f8c74b845b089a363a44fc32f1aed014e00487610f6e227c02986f90f0520ae01b80331d45014e004889f1e72044c0298ebf1d02408c019882b1ee6468c37b88f107222964464954f00ba386a52cc4bd14b120ae415870515d24b1a70dd0450ac63b9a69fc04d2c292ba60d0857f0671227e1f683db051e227c41581a503464c8c0d08551154713b419c4a598aa241124fdc05d270a4d1244fc72500121d843db83db07da0a3c415864107c627ec44f887b0462296244fc6470e4a06940d183db07da0a3c99180090e0a07943b0863907d220f42ec87ef0dc2007441e83ed113d29661f683e30f62155c16349fb87b60fb4147882b034a068c99181e50c72191c41985d903fa00bc44fd2cd0346067c0a38759167a2ba444f8a58905706940d193230aa21e147398e6f097239f23c2c785097a134c8204785a02a131c80f411380120fb40d183db034a044c3c2882b13f64c8c1478f3893f715444fd84d5099242824fdce73097639ba415c0090f0a1d84089805307da068c1ed81a513f61c0c991828f1056393c72f8e7704de00f4abe84c111da39cc46185631ca6292c538c5050f1120ae415811293f727ec26a84db203127ee73b84cd1cdd1e163c280fe9057137426d90588f0b044c029878513f613742648ebd006624c44158f7b2afa) (ReplayFast.packedGroup 6 0xf6c1f183e9258e15442a99311238a08dc4148351071a3b8c7b78f0f20f63ff40b782a306562f72162c01700a6012c7c9801700a601240258f63008e3c14066803107da0f8c96382370aa64c447f88edb238a0cac898835b28bd033600480cd0d3212d44a882c50d32033400484b512a216e234ccfb3139e3e8c530904513361c8c34c499b9f66273c7d1805b019a3f544cd902300720024742807b1ee622dc382828d041a4be41248345068e3c4c0d6909094c303344e78fb31f463f5402d899b204600e403d88b5255e46ec530908c939f3ecc0668fd51336408c4e7847103b2011c0248f131ee61bdc0409071116e4be494949cf933600240cf81a5034241147538f73051a01240608539139d3a9e02e899b20463a140238f130dee017401c807b116e4be4a8e90709d0b266c8118d458dee00e40cf81a5134701ec56288b704c64be4ab080c0933700240d1819f034a11bc025853f12a20304131828d1ee600dc7428fa303ce0764017904500aa01b4038807b1dce3d0c45b88b5262a4db49b3848513361bd484690951a8a268a742c03700b601ec45b88b5262a4abc9b391bb0d6242344d48ee701de158c2774d658e064f62530c5630aa203f252ad4bb0e79273e27583389263067c0d2893092b7098c0604931806200e401b8fc11eb614fc48cc28d01811a6601893ae819b002402980550d320334036806b123224c44ad89cf1d4e3e5c79680330e2a01ec45a936d29423e7a4e7c053019a01b448c80090d3224c44ad806b00aa1c5c4e780331d563ad47508d651d8e4734a2886e71d5a20d476449cf8e2e014c02a807b116a4abca2989cf05424ebc7e249cf8e2e4ebc826495b80a601547ea8ebf1f4642340199040926324c44ad89cf2089256e2648e84923303342ab8053019a01b434c891912b6411475f8fa3006651524adc699019a298448c80090ec2014c02a8a550e2a4ebc2538eb10066256c3818eb912e653dc2bc4a558d32014c02a8a549233246482e84c92075359675f8ea11d4e3b3426489a094c300243db80530d3201540d08a5514c200cc75f84c909de0ce2530c05300aa1a64066806d00121edc52a8d65139e51547d14a55a08a3ad481d88c78066136cabc40cd8d32014c02a80090c96190452a8705118e41147e28edd1d6a0214742954f116a508406682a314c24132742c4db207612d426a83612029231e0298055118e35f638a84c92765359638a84c9275d2fe63749370918f00247ea8ee71d7e273c463908d14aa1c1434c864b0c82298653087b70ad129863b0864b0c821e042c2856890e71d8443987b50f61295634c805300aa0024415893100f622dc98a8a5514c12b4610f82c694c341147e29495132e3d9a52ac82b00121a64498963500a60914112807100aa20ac0048699126201ec45a936d116e4c540118fd51ee63afc7738f4323462324463899b20461bd484690951347268c8484931a73658944e790451d6a136c26a903b202a3ce449849cf8992131c83849c19da612147bd469980a601d434c8244929f137c69e49038e3a46ec10c82ad1db11a66029806f00ea015400485130aa2239c34c8fdd1f823e3476c8fd51d56135415546998d32240c7778ee71dae530476d4903810222d41c892af136a240c4e0954b2119240e7d18fad28363e4a473c4df06c11a6600484b506c20b142dcd02309a641c2289c05307a701bc07c42a99dbe3cf475c8f9b010200cc042829f05510d8629891c0864f1e042bf8568837f3dac7c641bd8b820cbc5fc41138226073c0e98a60822729540e88b28819729fc52281d5152502260d181a50db21b6c0174009801202242c590608013002411580cb1dd601bc08940cb845600240658f4700e6044a065c1bf204e002400b808920c2032c742803700663ddc761870b139d032e19381bf204e002400b808920c2032c16d89cf01e61c2c12240cb801201547428077116a50840de80cb1d850c9e115800900ea044e08990488553032445a41bf83420ce45688e84832b0a7c1b19131272a0852004c00921120684742833909ba41da004ce850112418400482db204e00e40df8f1705523ddc37b81951f5208dc801953511d223c49b6839122623bac2a985572092426c02e871b064d06560048195037e3c5c1548f771fb20224830805b06c2253c95791bb2c7a426a1b0c08920c20b6c81386f71af90c9e25e84a68553022483082db204e00e40d181a503ca012415441bf832a022483082db204e00e41f681a307b6069402381bf05220794154c231005e3ea4238805b209212f4a2341bf833e06942c280c0832b02240799060801302248308ec30012065482485530aa23bac84d80851d0a015c11a814d1f5106560d0833902273a1426390768113044c7618089009611bc1b08eeb07a63ddc0ca8e85006e015c0df81d91f520c9c801936100f622dc45a82a9262a4abc8449545289a427441990a2864f3a146b2808908de044c761804b037e07647d48e85064e0d84775805707a63ddc01b819500f60aa411f9088837f0d840df432786c215cc07e41d9834606940f38075005d06fe320864b0ae615a2044c3d31eee409c37b804508ce15cc31c864b0a820d8477581df02263b0c0ca819f034a3a14267805700f62b1445b88b904c64be498a88e701824e1c24381f9008e144c28383ff1e2e)) (q (ReplayFast.packedGroup 6 0x3e6c7cf882b8d4e1a74359ca3114ba2a3c12081cf07822c92154c47103e60764154805b00ae3b5a154c3e308e207cc0ec83ed058e0aac0d281a30d6200bc0f2808904560334004939705521ecc3598edb1f260a7c3ac8acc8d6707940668009272e11c40f981d9055600e403d88b7116a4be495785130d6614149c39371291a21d2359c0cd001217fe37c87808a27067c0d28f550a2617fc56246b184560334004939708e207cc0ec82ab07da067c1f181a500aa01cc03782c70fca58bc154828d047a0304282882b007201ec45b88b525f24abc4df93710d6208643598fac90573cd47c9902b1fe21c74a2847e580461ca423886f90fc90aa62bb82a920324194367c039281515de0cf81a51ef640ac01b8ac500f6098c45b80c125f25032154c19f034a0aa413180c10a0a144c8dd94cb11f1144e7aa8f93006e020c9c342a9926e3d545628f928457144c0f982ab037e014c154822b00aa002406686f91d6a00cc03d88b5255e53bc0368f9723761b3c82643d38aee014a154c055004a40ec0ec807300de0aa2115c50500a60f4c11547e58ec21ecc3d887e50dc108ae0298055037e3ad401993de837f07cc0668009045600cc38d89311d6220ac75c8081117225cc0df957b0a0a15e20dfc0cd126208ac0198ebd00ba020445a936d287a3b3439388bb26264abc00481f30e363ae4029849d055616cc30d861f0bce1a6c7508ecf00d601c44e781be9263002406681f304561c6c01b80390df224c403f8f630a7e3dbc24d85b30d3a0204a6688ba9263002406681f304561c6c24e819f034a068414680c10a7e246627483388e3700dc01c819f034a1a647588f630a722462115c05d03e60334004819f034a08ac38d89310d3214e407780c104c60a3403d88b526da27045628edb090a40aa498d35f0e3708ac00480cd0df21d843d98781016e1e0a193c025274908ae0298009019a1274115871b064e01ac036805d00f622d49b6805d28aa129479685e71f3d0c9e37c87610f66192c32083268e37017403d88b526da4abc15580cd126206fc9d786b10e363b1c4648231138124c6029806d126106fe24e81bf2c5e459a498d4551d4d15de01180250df20fb41f187610f661c9437087e50f6215dc2ab8ad08fcb19041f183e90c8e206443d883d0fdd15de325864113461ec2155c00905561f92162d37125e24d9a155c95b1f9600240f982ab1f8a0b1402e80cd0df23f44274893100a63aac019954100f627ec7ee88b91fce1d843d9872512e6273c7f6869b0f0214142bb49cf8c96190443989a381d215a2498c00903e60aac7e282c500ba067c0d289310a7e0304131828d1eb601ec45b931528ea4d9a4adc00903e60aac7e282c5019a1a647e08fd100723f1402e8c9a8fcb07cc1558fc5058a08aa34cc4e51a790b1625a84bd09863a6a155c1f300120aac7e884d909a63f2c4a78fc085573f44162806f1db211c40f981d91f1a016c34c8eab05563f742a880f88d330b141f1847103e607641f6806f058e008c7c6805b019a1ca400486f90c8224c49cb807d1f8222dc45a92f9255e50ac4818fe11fba1d843d987b10dc21f9441e887a858b11c40f981d91f1a016c06680090346067c0d28053005e0224498939703ca3f047ad86f7058a268a2ffc50512b50b1637c84cf1f961f2429c878083e7005c029804b058a3f040f9801700a6011c1628eff00923d6c0258fc1019a17fc11b8fbd2a423f422ffc2c5002e014c0258fc100923d6c37b80471dfe00c47c6805b00f622dc97c92931fa10b1600b80530092011c0258031019a0b142ff8699139e3b0c11b8e8500ba3b247278ed300fa298445a936d13813b4e815953d1db5393e00b8053008e00c47278f1a9d93393c8034a61a7222982742d0151e0e3d9c7428ff49d87005c02982c50d32192c32080ef0acd3afe0ea81d3172d3ab60e88ba0939f005c029804b0f091a6600489cf019917fe2ff82c5002e014c00480cd0d32005c029804b1f263e5c25e80311d4f393c7d649cf802e1a6402945ff802e014c02582c50f0a002406686990bfd266e39194068bff00c402d807b116a4abc9b691bb25fa4132162c01700a60334162820f0b72016c3948049008e012c018801b003a002437c92c70bfe266c77b807b158a22dc45a826325f24abc9c391bb0a0a526478d499b80964b1c02d80490062002403d88b7116a4be495791bb13364a4c9b88f6f20f6141456282632931266e02480090dee3dec34cc6f90ec21ecc3c080bd0f0517fe963805b00123c147b194a70a7a0af445a902b205a4abc3b086e10fca40c439089a90ac63b6a162c0cd058a17fc271822a8bff033400b805300920b1434c804b0062273c11b8ea7010222dc45d92f9262a4c944cd8ff10bfe3d7a4cdc01700a6012c02380491336191c31c85db00623ab47b185bf035a3dfc41e83db0c820f8c31c845b0d4a3e1c226869b1c0d3ab61958a612a8a40b441e947d206d3a9e80f8f6f1ffa3a1637b90a494c31bdca9a49cf802e014c16280471e1e005c02980471e160204a6c88b893374064785807f1ff2548482c4699858a005c0298049008e012c0188f931df63d5437b8081116e4be4a8e8f9e8b73005c02980490346190432381a1266209041e3883b076205ec30442c5858a134c7cf84d3019a005c25a92b900a60124023804b07da) (q (ReplayFast.packedGroup 6 0x13ec4ef445f8866117a2bbc67512b107660ec85769ce71b9c6af45398dea14e2737c5a52bf5327e06c8c9e959f00d45674e6b882655b2733c05b28b5398e022950e84ab0184a0941e383c6095249dc46b127513e623584f8927311ac49c4ad18cfe2b42551c4271545397e3418580903f1a3c40f4e5b808a4e1a72bc06922cd2d0e1748b429ca7196c9b141ad89a65172021c0430359345e2038d169c9f10549284e258cda4e9a6cac40f0369073634881cc8f271c143c945b98e0e16e20ecc47103b135de03a93409acb01449954d45886656da69ed1c112a20a3a64dd295036e022c9834ae9827606e2568c42d10d92b3610e93e6954719ec94e4a61903a209cb104a598d0a10ec43d41cd887a03ac0e649dfa916150a4ebc0b32871273e05a8d848f670bf43aa87b29383208c1c646a58f4a222c8e345818cce1604352436993d221bc435862b06d223ca4d1c3e107aa0bd4148499b882606d200ac085007600524b9c0df01ed117e17c845e92bf1a444adc0df2545256630892c4926310dc8e849198d26110443d49159006564a481c7a3238d23fe951833891a710441de81fb275255aa40fc7ad103e21da45cc3e107aa0bdc3be8294913f208443b487980da4f3a43ac04f27de565a439c66f036d20ae3d486e08fcb10fc3d288788f7f207ca3147b788821a4c8e3887b0f3a518a3d9c1fb077a092a3c9c049051a083229dc4fb0c9a14bc2b6452b8a5614ec3264377807258da1bac37707960dd238dc75b0f251ace1e489668d631704198811e8d37016ca29464b8dd24ba4a2e45ffa5f24c544ac45b9809e53aa2bbc6fd09c2550c03a948f257215c633584fb27a514e619881f88a2701a43df44e38dd61cea1e9c57f0f150b161b1821a81df14c43c04089839e37fa004c0ef001203f2029c26305b10026077805307da0f8c04482cd11a6014c0048e8101de0f8c044961b058a39f4ab381a1093a13141e9804b15450f4e0d181a5034200bc74e83388013002407783ed07c6022416687b70ec2014cab385390bfd022607780531cfa559c00481a101120f4c3e4823105b639bc27185511ce612e485544e3846e559c7298e670c96190474482a314b215c473582db1cde39f41ed863907d2191c23881d9008e20f472b85db06a23a342df889e87a7022402980ef1cfa559c0048e8107a63a2438884e31ce611c40ec8d65008e39bc45e8e5689c7192c32092bc87a7014c7409567001214e40778e531cfa1d842a887b71ce6018c2628715094e257c4da89c7296a3a32044c2c500a603bc7298e7d1cce00247318061011239cc1e98e81098a50421e9c053001239f416280ef1ca6398c03080891ce6399cab382db1cde12e4a0840899cc6559c29c8e671aca15447378e8907a6022474043d38dd213444ef40898df21f242dc80890f010b160299567001214e40778e7d1cce0fb40cf83e3034a009400b80550182098c1468e5f058a12d44a88e6f097213440668e731d0223a40ec92af1cc60b1c8dd87e51d110b160d090aa81df014cab380ef00a60b140378e731cfa01ac72d85e700da398c39186410c8e181c02a8e67001218e473b84bf29f254444d08e8912c2257c74888ff136a1cb48b38999053639ac43988350d4a3a5c746869b138e38943ac8e80858b014c73e95670c8218e40d080ef1cee1a9c34e82c51cde132c19c84e909e211c41e981d9046208dc0238e5f1cd6548472b43d388e2068473e8e6f09960ce434e81a3033e06943ab84e3005e297454781cf07a628c2271ce6f1cfa559c31c8647008e395c2ed85bf1c790f4e0f28b2507820902162c1a3033e06940d0846f00964c8c01781e70d6507ce37b81f2855702dc3c042a98092092a115c069133507ce02282c4837f01a44eb414d889a2cba066c0450dee4d9a029c009019a07cc0df80530f0a1a6448a405383e60334004864b07da19041f1847103b20534029806f058e1f942b6847103e6076400480cd037e1a641158f9309a63e7a115c0cd055606fc23881f303b20534029807300de00241f183ed058e1f9434c871b0f920aa402a822b047a4e6c574422b87a6134c11543d39e7e06547fe42a99db6134c771414d88e207cc0ec81bf096a00244a8814d00b6015c6bb85531dad05360df84b5001225440a68553258d05360df84b5001225440a68551258d053623881f303b206fc25a800912a20aa400180391f263b6c0a6902a8553192c320856d037e12d4004895108e207cc0ec82ab033e069429c80c104c60aa42698f9f126e41ea154cf93045714f481541bf855607cc00480cd07da0f8c11587c9037e11c40ec84e30aa60b1c2a8962f1b2906fe00480cd03e608ac38d8699037e0aac80a82a900a6015403d88b5255e0f4c0368f972376155c82643d38c8206fc31c864b0c8e002406681f304561a6480a82a91d6a0aac38d805300aa01ec45b9315234651dc45a92af07a641344819384855300240cf81a50a7203bc0608edd051a015c6a28f668457192c32082a90ace0aa40df8009019a08ac37c87610f66144c0d084771231144e9dc9014855308ac15581f3019a00240d1819f0c8218e40d281a108e207649cb86b1005e079415488750a264064415901e8a2711c40ec81a5034600bc0f28513007201ec45a92af2376158c2bb45138a263e4a43ac1e5033e190431c81a100b6) (ReplayFast.packedGroup 6 0x530aa03d2db10c10e3e1849384844f05ac113838ea7eb088c1244f059e0a302a737c66d1cdd4fae33681b6a35b0ec410e91ad12614f9e3848804a7bf01c4987431f863e0fca101c3bd04054f0e05c9327825a06c21c1c4411faa149c0c0431f87060c7a13fc919081e401c220869303920dfc7f893cd238e067c428831f07e6024413f81b10a4e4c9a3f5d2c90fd619329dcc20d009a064a9d9c68b2be90c7e085831e8fdb0eec1008240863f1fb418f528982960702074c0e9059510062009288a75f0f1c0c852898cba4a229d4c1970332314a9d3c70110094e960d887f702224b82315c66f025a18aa15fc161057d4ab69568aa2a73b0ff41cb8e53257f4afc9ba539b900655729cbc15323693c3e3468f0e9dd710547754ae98cda105405c8ae884cf0ffc133832d0646510219bc3f7066d1fa608587e8a72b0134147462b817606ca153c9e90c560a9a9c4c3fd10c14e1e40d88252795407e073901f005d4dee399937aa70b093c1ff88a6a6cb103ca7153638806218a9b0c7050495241648288a7065209e29afc62510c14d06207843308bb0f0c22e508da11a35c2995c1ff05254c861e3931f8eaa0922981c82310fd3dae21d8f6aa51f264c40a51a7881a0bcca89514988464a3a19ac30906691fbe31891a68b5f16bc3f748698f1a21a20aec42f229105660ae800b02b14bf60fe824aa5e31fcc4d351cd905221321e7c3cf060e473205ec1fd017a0a4a974c6c50f614b5e21992d6a5bf0c641c64deb883610846f54e438cfa390a134c26927894b1e1ea8f54a58b10bc1d4845aa5831ca43704f679ece0aca95ec75904914a76447887aa4a3083c06182c69b2710ec411888f1b2547463d39298857f0c645664091857e02428e6c38b041e0ac28dac42710224f0c55151ab8636468e3fd931ea2cf1fc442451458ffe213a855c7ff0dc1429623a846f0bb10126024804706a1428e31e92a2a13b1d5c125509b87f209ea7bdc2011ef542569869294a1231e9ca34508d8ede38d2844c8071edd122e2459302a0f71c043c14b8b964a22145c5507783d2079c164505d81ca417242ed3f510b941c68f891ab04ee4512832d3f504f94186382878282eb05d40b8802ea0bb0b2cb098227005d3b764298edca0b3011c024835684c319ac99040918122098279cc66f08263ce2826c9850be141262b6856b0a02561a09ec8030cda04f2822c43b2b993e5e203827b27ea218a09ec13d2541090e3aa824286d310ac4868368842704cc7cb421184260844a9b42a7884627a449182a711e5408e21a9022a0831d4c427503b8cd6150281bc8010ffa3a6a818c691256540b621a8f54a0571d543ef50278b123ea2811c8931ea90b7e12b82df0521407e0b2946ea03305acac1434187ce0d0414850158aae4a8a803c43308b9400e39887b09ffb160c3ed45ab8b56206c3fe8b888ecf4f2c3b386e09ff31cd44264ff5831e0d3c4254ff1839201ac9514fe7882204e405c81b086bb276c4f48aa2854b0d741524fe1895a1a242b3495d93da2a8a00ac5c1002920ae347881f105621f2152c42306ca0a944ae4fdd8eb2091a7ecc2f3253d3f5641189189fa316f490d4e898f463a22764c66d1d913f2e3d18f629c3f052c1c9480f8cbe1464430480b9016203c70f40bf817e3f163378f6c9d3b222c7aa493f8626082449f88531d393f069ce87f89f7b0ff442f486b8f4621fa315c62b10d90a9e153886a9d3b0c4c49f843710aa3a727d6c803026e0d5a7d4c75309dd080e400820306ad3e8e3be82928f6f471c3cb87b69f3f097c3b34f9b895a13a27cbc20106ad3e4e1f082969f1b201c98b4f558f463d527bfc68f28d13dee0998350824301ac0c5411d895a15aa002c121000a04727bbc1eb1ddd08a611492de9ee705a40e6420988220824400835286d30da41584f6f8ea6212a468c16511a13a9e3b48ea69ed722044118d929dd702fc7754f678882030ca694f6391164cf27afc61325893d6e0af958c81cf039c9f54f558d1e21f27a3c5a527f50a9e1e782a706e13d0e4ee886081cb03a40724f3f83460c549604f3d840e04cc1ab4f398272568279ac8811a253cb60f683509e3719c43264f17825204e40174ed78cd63b5a789c41d083e339a787d61903910cfe20883e7067e0a3a785d4af03213c1e3ac884a9e0b30d40a98bc09dff0f9c1ec83529df704940174b89862e1fba5c2cb8517121b8277bc65f0cc632a24dbc821136d1d9e28087669ddf0c540174eeb8cde06e276fc41d1dbd3b9e3a9888b0fb93b8e44589029dbf106c6bf4edd862e0fca273c46f08e2139a4e1c97513853b6e025849a9db3009c0c047eb8fd61b8276bc48b0a813b4e24585de867b0cf41f94ecd8d26110443f4ec9827a06e2763c3450525326e3368c9a9d87222c97f4ebd9046470a75cc78d238d3ad64838daa9c4b104c7124eb1826e177a755c20304953a9e17b88d29d430c4c10e838a9d3b1b8441382290715250e3ac884e904f207441386e09213250c4844e9b8f321e7c3704e91920e09ea746c41325293a262c487dc983f07ec12547a18d1215b23cdc79b0f421b8215ec04105791ac602086b08c97137432545138982144a0cac05b032918b62868c1e8c47188c3164e85898e58ca4fdc4c713f52a0e1ff8a829d031bdca924e778e2a54ea4efc4d1298d055e25d815692b3)))) (q (q (ReplayFast.packedGroup 6 0x523c335922f0c3e01642379011031e45c49a995612542287c01a81010c7612cc03c937b00de22dca7888cb0ec2047c3589433064235948d848c9a45e013c0288357031e45c48d8833117e9187e2d985c1291e013c8b844e5a43620ec41b84e5244213848e444e5a43620ec4198837245e489c3a8805d1192475430f85b30b8245c4027849b291e14142729223244e1a744b8461f906e20ec02e88c923aa187ca6b898a8c3f20dc41d805d1192187c8ea48c9a43620ec4198837245e1d443ac82350eaa08c48fa91b10dea00dc46491470096254424b922b04e202dc6b1461fa43620ec41b92272aaa017430f869d24460b6c98d9146a73f179c30d521b906e20ec90d9227106648bc87b81ad12ae22fc01c93e500f6017402c9221231e1d648e449c58e464e7a16ec51b007e0b744e253e5907620dc90d922709a643da35ec7f90d7a54ca9dfc4790b9143be90e921309a643ba7e8cfd1244d4d6e22081c89fa33f44917522587aa0f5c8e48d77071147f687684b921dd433e882832d21d9433686684b9219d47de25e91b6a15735ac3b78e2ca0b330ac5ec809b175540de6188c3b0c2e3082803d22710ae48927cfd125225a215c8944f0f88663c3a7adc58726b50bce179840d0ec53cf61cb84528b97394c3fb85ca9def10b40e04eaba3fa135426491f692870f1c4a14e85806e3a126c1c42521550afe1d782be84270eec1094b3d881e401a47ac1271eb516be32a8ef68a73010429c445f881a117a18ec31d0b5d0fb63d58f9e87b70fb4004876907b60a52413c03700fd1eee03488f48193017c064479980d64f923b9cc110c2e3052275c4271af501b61de806c811b037c07e406d80da0bf479e406d811a1f0c3dd806d0b2203fc07e80df01b603542b18565104e02b471280b502b6092475585fb09361dcc275847506721e64aa148279d5a483caae4799967a20a4302477386261e6481b88271d3616bc017408d860602321c2c421083a106c6c142a9a0b20302046c59101fa035406d80e101fe564c23882a9082602b405a94c71eee200441e93bf0fb213c40468155138652ac3c484b3005e21542d6810f0492543c1c294748553164407e80d501fe564ca8e87c7055203043b987790a7e13c4a888248ab27164407f856b01aa036c06f889700da564c3e395a1016a3ab2ad0d3c9138656847468f170d961b643c455a185520302ac9c5912a3952ae4e18f17295553ae23881e729d5550ea9a8ebf243f43f426691229f5b174c1a84a45880e217a1a7c1d3143101b61df806d0f761f0c3d38249069e092a48ac695148901b6181859100da13ec3aa9321168e1f6448a80e1069f0efc0c98191069e52bc4254f43988e2a8c62b4a7b99f62a8c6884915922a15aa520ca4114f501b61df8f3d00d92cf653f8b410c222cf23abc133040e0d42100c3fd1e8501b61df85910eaa056c9908eab168e1f643c482010db21404aa18075122a038406a806d005e3eb418a87571aed24563f794f101f21e8448a921f09e235daaa1c5910fb23aac3c486d902b615ac94880e101b6035431d806d005e3ddc0928161021d3eb61df81371006550c5b285df02c24c8a5b2c3bf1f5929fe30a861716c90c560928314948b044c53f81d5148934c633b86790cea34c2ac3c7070935560e6bb856aaadb1a24303556b80e612caab4c7370dc1522e0258496a43f14fca455205a1da12ec87751fda3fa12f49024767a42e12f490f425b8dc2096c3b35567928e114aa9bd53521d343f4a9b9122a1cb43a487184bb21c9558632186350bb9557e1ef83d506a554f60f2953caabb17ec124554f8bca128aaa5c63f0c92159aa88c1e72a2101b6124806d2a1d550e09b818e9d93104c764554189aa48fa79ec755183d0d0620882071e7a0d041a85535aa6a491c25e925caa7b07a4148553baa6a43f4a9bc4bb221954d626484d52465549e32986511bf554968e4884aaa3b1d543ec45458afa1512a88c4710e6e35dc2d586e0aa1f09243ec8155261d53de3b48008862b16b418a54eb8e6e5882249d1c10926228c3838356a9c71bec37f8352a9c3532c24a54d98402013c1ab53c1884e4f041bc54d3982a184460b54cd8cae194c3288ca4868310441a054cb882604e402581b0a92f1b24a4b54c788263ddc1aa835303ca3c5aa61c30301f95306a57860482b707940ad546383ca518aa5ac49700361b82a55c04901815166668876f1a3d02c6058802e93871b34a2c4315862a549a0aac6c502a915e64e1857894f729ec0e88a50a93304940c24a4183a60754520549587aa21fa77dc0471df5518e0f382408eaf1d5ca3184f109de4714abd83a304953afe92b926d0992446a626cc4d2c52323a626c1d303aa3132756cebf1d5a3afc5db548d8e06124aa45c7031db50d0e28d8d5c867b0d0c19e547d90a20c4ca7054758826067c777d2d31dde0fca05fc77d0b0602fa439c0b510e5518e3ab82452af613c21b8c41b06e1518605980fea8bf18cc087545d8cea569aa2dc6750be13b6600f8ed8a8a72f346898c12a8a319b472749d185ea27429fac3b30e924fd2a24c0df2c0151060108017028d42ae33e815303811fee3fd90aaa86713ec05b85852669504e21c895ea823108420f8d34a81b037c9e6487b87aa21eaa05c66d25414d96982819284ff09fc9b2495b8d2210cc4ad5409843a) (q (ReplayFast.packedGroup 6 0x478c1188579225a473c8e4808503b2016402782bd22f500ee01d84b509b215e40ac81a92392017a0d4c23121c1017e26c90e121ae076419694d9009e017a01dc4b524fa478411885792242209c03f91c92a8a021447880592aa1005600288370af2001441b801520da421426c8e96802b20dc4198005001e056400a84b52392021403280790ea200ec8e780510afa08ec2d9920d02020c84197820d22f6098c2e882d70abe24dc941403b906e20cc002800f02b2005425a91c9010a01e43a887270352136403f81e50afa470411d85b32416040419791790ba200ec259806f05ae157c8b0927b032a1c740018e1a807711bc01d41a9801e20dc419800502b2005425a91c9010a019403c875121ae01442be823b0b6643ac0808321065e083486082630ba206a201dc81b0bfa00ec37041a985ae157c49b913482030d8c1cd892d02024abc35c4159a50a49f426c9136802b01e441b8005096a472404283630ea20cb437a8015291e16cc1cd8101925e24b44e492af0d7902168ce919f09b2432a02fc18f17fd00ee27e93ee802b00c48be400f800a20dc843906f09b23a62002c46f096a1d44393883705b600142a9803b001e0f941ee885307de215477a85510dc252d485681e503ce14c414b8f891f760b448548277055a2a82007c03b000a154c25a91c900f220ec4198837001e42cc7a88ef3002a07647dc8e9706c600cc0ca917d1fda08ec7c34015a10a42cc31c864729b2013c0c78f250bba06f2007c03b096a00142a7855323921d5441d8727001e005c0278051002a1544259818f041e17e42a682410c9a14ec95b866d05ea4162007c1d9001d0056002803b096a154c8e482db00f220ec419883729b2013c028818f00be43848f491e3230e455c8b691a900b20cbc08081df141a005202fc23501e900ee0028553096a472416d8833106e3b448a8913d2272017c85d803b228608c40ec9141009e0af489d403b85b620dc03c84b5000a472489e8ecf10664544768820f06c6003c018805122fa4502007c54f23921d4441d88330e4e20dca4784970d3214bc29493ef25424cc401185510109002e196954511de4c940d44005906e20cc3a8807900160b6c002803b00b6056401988c5000a20dc16d815910661d4403c800b001e00cc01d805b0c3e12d42be852d007b2b64aa2400f800a20dc16d8159006620cc3a88079001600ec007850500b6187c2488077116e22ec4609315264a5514296823b007a46ec0d48321041a098c52581e3098e45942ab928283c714f42ab915e8353112c1cf4159a29a131c8a5403da41a131c903400f8c3e12d424b91c1006214b4aa288f10722003a01dd1e3098e477a007c03100b601da002c8371066187c3a8807900160b6c25a883b225a42ec88c800f047614b419686f5007a07e447688ef1186233401d92b7092e16cc0278005218100ee01e85050a6244cc13b8a4b0a523a5c74c90bd00764304027948f0aaa4fba01dc5c1000b06a4002400fa1c21c8c85d912d096a090487583610afa470489985b30a0a14bc294827302b2432c00790c126a64a8401d832f0b52070c1ad81e3217a01ac0c9818083c7095452588c311f1070e9aa9346801f3a5c74c800f27dd05662f3899906c623eca029325262605641ce81d30c31003e87581050c02112c007806b038606141ad9343268d003e85d90eb0e4654c485e400b85b612d411882350a5a187c005804f291e125c34c85b30a0a003c01b954511da23c4461839103c6017403b41e3806e481c8a5826f26d201da007c32d0dea43ac85d913303ee09bc47688ef1242272c3fc86c10ee1002e29581e30016430485d803b0a7245f4477800f2a2d002e01b800b2a89078e896926522f6017415e400f883623bc4e588cd11d21bd4107880700163a5487590c12176111c2e086b104de1fe40078101061e1b048658379295e249414d81e3114d002e478839111de233474291770d62002c15e461fa50a44dc263926a8a7b481c8ef853d24d115e62bc861f24ca130c939461f898e136492d4579a25a448425f91188a5b435c8e784c7237d14ae195832d22fd1396269803923c648340ca919e89c348f42699264823f4594269915c81930324884912d09964482064c0c909b2134c92240c9a49e133c93940a1814244b425e924e814312e42639108810b19ac9a992a10c7619142d387eb2aae0f9c1f0838910fa20ba03cc079096a486c41d8833106e48bc9138751010a013c0289171236243dc29c84c711e248841c891c9159e463a042c4b5202643dc26c84c7244648849ec894f0aa647240ec91472456456c8c791d50066015c0428077116e22d498a80c903ee0a7c2954079907620dc87b88371076486c91384e5231e01e49108833245e1d443ac861f273e52a44c74079906e20ec809921b106613948c784e1119207648ea942d0a0a01643a8811f24464f644a78553228e48ac8ad8033010a01e445b88c1014209dc139852ba36208ec8fa411f906e1c9c419883b0ea2486c27284e1119250b42b9811f0a0a523c80890130a5614fc296922b27de17f4259806f0abe456c916871d0eb60ab42bc87948a57486c3a884e1106e20cc41d84e5231e2324a478727285a047c2e8866b00b2404480991471eda00cc29580790bfa22d4259942100de157c8ad95472459047e913918f1192) (ReplayFast.packedGroup 6 0x1bfc960439b9f22079408f8e6d00b60e6c806872109aa512c26a80390903016ca0a439b88e22154324885307e218fc31b88512392180c399937b096a20bc371875106b6086c800411f890208ec08f8e6d1f224004799805b0e2e0e6c806853b0a9e3fcca2589b5072214f22a7ce6d0476400429d805b10aa19241f8863f0c6e0794237870b26f63fdc4bc8e6d0476400429d87170aaa402c2a78287286a40122aac7172989153e31f81e508de18dc42a864907e21c2c9bd8ff71a7e3c0401a951b1ffd14ee26a84c91fe63fdc39981948737047c7368f9100b63ccc240823b2002507c47e92af072226b41cd853b09ba3ffa29dce73201634fca538f008737120411d811f20023e44799941f255e26b438b828703c74f5c802411f890208ec08f853b03c63e9402d946d11fa0e441cd9025007201da1cdc23b1f4a51b447e83910aaa08ec7d282db80b60a142a78ec083c7120408f853b05b60e6c294855f1f561b940f184dd1f41157e1cd85290e2614ec02d946d11fa4abc1c889ad27ae2754190855f0a7a40a22afc5291aca0a14762854f806601da1cdc7130a760bdc1cd87410e76136c26a84c90d6a1b942a7836528da23ec4c9881510ce155480d87d5207115566b2832113a9153e7ce8f951f32239c7d5439b935a26cc4da92af264a0e44a368f2f00b20d9c1cd853d064235947ca42db823e1c4c240853b100e08ec16d82f70a9e3cbc7d780590f8a1f0c3dc8f9d1f56136c372873d108e26d469f8391294e3bf216dc52905b61b942a78faa85b71c4c39d89ad255e078c26d946d05b63eba0f1c7130e76078c02d88ce83c726d41c889ad290e3cbc1b381e328450b6e26a84c905b63e62294c8550a51153e02d944d11fa0e44040805b289a23f41c8853d09ba13242a642db8e5e065416d454da086408483e872f032914ee11d8e831cca3974a0f92af135a23ec4c983650e2e1cec35a88170bd239fa294c28720c1047e240823b023e14a47418e651cba3a4c38b94850e664abc0ca89ad1ce24d5c73f452988e2215432483f10c7e18dc0f285291f4a3cbc7da80590e664dec0ca87091f2a3ec429e8fa10a7622da294c5290e66425c7a7948511fa0e4404084dd210514f626a95708a53016c238885510a607940ca86e10dc61c24294853d0e2e016c162873f1e6e3d347a0853b135d14f62949025212600e403e88b720e614ee97c81ac8a5314a4298d0250a57134c839452989ba1354810411f890208ec1f583e5071214a40ca84a72186047c2958e831cca5404738452b823e14c4295411f90a621447a28f4f1e763cdc08f882f0bc612a4a1794da8a630d8c2988999290a411a298c85310a223ec47e94050722508c03e85e3007220bc819452b9f4a3e641bb8f948a53120411d870f0a523e947328f2f1f321324298852b116914c626480808a574db4a508fa08a53120411d85290e5a425c7498f4f20a613249d894848a53430c240823b07d60f941c4852906c639747a28f3b099225e4295452fa6da4ce2294c63f0c8a181c38794b1255e26b411d8529208e413c99d8e750a5b137482145298e1e52c495789ad11fa0e4447d93250d8a08ec295852905ee14b429784e59d061314272452f89920e6c08083211ac914b63a08e83073601f41908031041914ae72e8f451e96132499d45298a5212d4a2245299bbe379c2f384e5a0e613862648e7e890309243a48480897740e425e8e98890307941f583e50712092437f848110aa214c0ca86e108e2129c3ac863f0c8a11c430783eb07ca0e244288aff16822d44408900d1f6a0d8c7a744a7894e39fc82184bd2041129e2538e71098e405a253c4b909a639d2240c85510a618fc4288727105e587c3704447888e4084266905a8193032439d444789a2135c80d43799d5a4eea16dc55120350b5e4128604857b0af425d84c520410af682184d1202d078e2f48fa083b31ccc301882e837b3fdc0348f9083531fc43b4885a8087215442981e5032a1b8481287090086424a0cac85510a60794237870b0dc1056637685bd0a2a120208fc7150e2e3e62080d047204a12f474140c98dd21b9c81740a1910e38a2042c40f0361017e3928731048900ee25b85150dde129c0009370801f072419c400b886a4a72002c4fb2639000e41b8005002a0324050800300f220cc007800b046a478c26990e0802b02842709118801720dc4198079000a000c05080c9001e154c00a81a9226e43ac86b80450015005601c84d3023e4a148f19131046222dc8e793152a89003e92a91db221248f411885532372457401b913111d65512001c837106601e400284b5002a4954001823b014244248dc923d006e472401d917c8007003c92284b52402017c8ae8061053e0284884923d239246541b18195042a000ca39405f8aa6028491e403b86c6465200ac837106601e4002800f002a12d426984b90076472488c403b906e20cc03c8005001e005425c84d300be00ec11d80c921964464875855306c6019485e829f042a23ec992839d089643aa02fc837106601e4002800f002a134c89b403b906e20cc03c8005001e00542de84d300760cb408090ca807720dc86b4015841e12d4927928524e602848969265007247242a9919f023e0d8c272917d0476473a007c573019100163aa84b500f220ec4198837000a003c00a803b250a))) (q (ReplayFast.packedGroup 6 0x20410280c908ee08ac82d854d09b64cea102c2050193032442983470e1220142d9828705b71ba426a9466850f4084115c4dd13b1081611586e50e8212d426e836120f1032638b80c882af016c02180810472055c26e84d509920812142cfcd28ae46ec833903d0ac63b82102cfd3237615320dfc6e910a60d1c38488050b66121c973810282af3ecc021410189021cf2041c72f208d010e040823d1f4a3a0c11c83bd00863d14080811f204a3594041853f208d047e2958e8282030ef411e8e8300b608e47eb885510a607940809025007201ec45b88b525f24abc8dd908f023e411c238872f0dc21b8c3829371211614542a8905e823f546c839410180b63f5c0ca8d650106098c82389a1023e425a021c081077a0f1c11e8fa51d0608e47eb8157204a00e4080852b229e11c4741805b10aa214c0f288b7116a4be495791bb211e1cbc37080430dc6081478a9467020a5462080ce83204a3e9482381011139055e7d2805b1fae06546b2826302ae047e396811e82af3e940419047212e055c760803313f641ca0abc083208e1c2c028846f00b607940ab855b0a6641cc25a957b0b6622a20abcfd720be130ca138ee900d6022c01781051e2a00d4a2a411f926e423a041c1950e5e423c131805b126e3f5a040c11f02ae0204289839b04923e940419097050a01441438215037e3c52143d09728da23f41c882da850b020c8128039212e51b447e839100b614ac03e42159a7e212a0dfc9ab13aa424c19095ae810718fc10a81e50c6e215432483f101064094237937b208e14fc0419025032a1cb4847863f042a079431b88550c920fc4237937b208e016c0df8f15006a511a0dfc1bf1dd201ac0ca870f020a4c8c045953f1d81020e10a8477007212240419073229e22dc97c828721161bbc14292931a7e3c52143c855050e1e2469f850509063c52041c4770106122625a91c90201020e8498039010606b4839408380b6020a142c03900b60a14760851b0911085602d885310a21b1438590250072085482381010e461b3ca58835b105e178c8d79072842b409402d885510a621448e48603096a20bc1ad86cf2962085438e829b211e1ec43e284f08a9f411c03d853f898e41ca1cdc74903ca1bfc0aa823b0a26055c42a8853032a1b841cd90170072129c29f8fc707ba0f9441b875908b6539c82b453f9f32414c29dd46d11fa0e448a7439b873612f43aa8759169d0e6e1cd90331f860f741f288370eb2116c81c84a729cd0e6e1cd8f948a2702040ab81e51d0608ec37f8749032a055442a88530dc2144c74984a71cd20f741f288370eb2116ca738e988a2739941cdc3e507d6201c1b2838b0eaa2c320aac85510a611c4960408182ae047c39c8249010205547328e712a5e39d41cd80610a263952294c5631d15144e38b85130aa639e2289cb3901da39421cdd52f1cea1c5c4298851051226b4957944d29623a4c1ad81d885131ba4115c7170e7505560aa81e389921d04264805d12f1055604087390492055c08f81e503c63e5402d871702aa51b495789ad22aa136c80d93d720521f3c2944155a02e214c428903302aa180c39991c90dc620bc25a835b0435078e26a94d103c61354374822b072226d408182888457078c11582899f6206b47d041e389aa1ba40f1871314a9078e38484d50dd22154324885307e218fc31b81e503c611c4370937b0e1e1cfc4da83910511078e26a86e900723e6408189b50722078c82142899f6a08ae02d853c82ab215432483f10c7e18dc819901708e24dea040c1570e720924040822b0a260a24264839b02aa00cca64914e8a270a242eb854e82ab1ce41248513032a1b943738ecb213e0a1429f81548a27055c39c8249010208ac144839b09924f6a1cdc4c91f420e6c0198ea9050a34fc7d894bb138d0e6e29d89eb050e1b9c69f8fb08513132402e82891dfa5324a5342898992017424e81950e720e6c2779447099200d41448f111e1a2544a418f191e461b9439685131e390e6e1cd80f30511153e24e870b00a21ce424d857d0b2613ba29dc9bd1f550e6e2649454851300cc01a8e9e8457020473287431cfd02060ca870f0e1611bc39c824902ae215432483f10c7e0f9431b885107d607940408e651cea07849bd872f07163a4c745836504560a242948ded16163a1c372875b27ae26bc4d38809095e379a144c1950e1e0bdc3e68d651d0e0c849eb8765136508ae31f870b03ca11bc31b88550c920fc49bd884c8103065439c8249010208ac7cc904b00b60a1c29481550f9e14fc81e88c71d6d08ae04081570e720924385846f10aa19241f8863f0c6e07949bd822b0a521f34426422b9f56027c83c805b09ba4552040c1570102065431f870b03ca11bc31b88550c920fc49bd86e50e1e0a24115873b1f4226d426e94b885130654387908309ba291a040c289136a0e4404090428513065438793d684570a24a3641e389ba453a0abce6d02ae3fcc1158ff7032a1ca480081e3136a0e447ff808189ba02020f1c1950e524004387874109b63fec47381e28457055c7f9819504561d24800422b9cda3e4402d8d7c82af3e441cd8ff704564004736805b02ad08ae736839b1fee12f47c8823b1f7e08ac392853a84573efc7c8822b0a7753e4804422b8eaa215442887b1053608aa1cdc85510a60794238839b2002) (q (ReplayFast.packedGroup 6 0x120c27685850a2514a64418b948a272dbc23c8b5e89db1b2c1a3846f08e254ec89186d908ea0d142ec86310f022df430288371f3d0d1e5be86cb08e2070c25c84d1221e445436c846f08ea0d1c1a285d90c6218143c0800310ae44421a3c1c30b7a2dba0e1c46f03860d1c17f90e2868f11bc87e847121f2131487f83471066441c2f28b7d09d311c423a9502868f0b4c23790fd08e243e426290ff03860f0c24383470c26185c5bb868908e211d4a488604868f0b4c23790fd08e243e426290ff03860f0c23a8461106e441c1a385d90c6218142f28b7c868f11bc87e848708e211d45b4950314fd070e23790fd08e243e426290ff090e13a423790fd0386438c2388347002a43e426290ff1086112c1b0434788de070c87190fd08e22cbc2268a3b078e47f211fc68b068d070e23790fd08e243e426290ff0476433411a90d9047e43b424384e9089e0054001883d220e433c1b281c289d311bc23a8b29143a185430b869f16462c7c00193fd1cde2452273c44f165d139687c848989a2443a243c4870b1e0a32243c58f090711c4237848321fa443425b911a890711c423784830986133c919448388e211bc91f84bd24ad11ce238846f0f0a39f222dc47108de162c274439b887a4a8a146c28d08e211bc1cd90f9097e43ea1cdc4cb0972442a146c4d305190d86238846f23fa43c21a3c47108ea54aa1a2c66b21490bbe23884730d22037c2b442dd8db21b4c36582db8dba2e12146c47108de13642639230851307445d542879956348c0e78e0084ab095435d877080f7015c26d807a847b0164ab9423981be0ce2117c05d006e1752116c40f05dd085e75590e483c71f641498d6283b315d4626411383564bdc35140cb8226032a0dfc76125d21e020cac045090d0566353889a82031c5c080411f82b24be44d79434819350ac973935681031d4c273406590aa214415c900280a3219c5ca403f92be0ce201dd3811cf2132481e4033806608c401f803b0e6e0654028811f09aa134473f40519ce2409426e9020807700fc01d8033046239d42969046807f00ec0198231007e01940198231007e0794029870900a23ecc01c909320e62ad4a154051810200fc019823100a1020601f803b006608c40f2870b00a601967d9904680a7215442984712ad101467d99024807f00ec019822f045a08c442a885303ca3a0c73a84710e6e065437087050e123a1c7368e8f0e8226cc99289af25f239c403a87371cfe0564a158e79007e39442a88e8b1cf239a43c68051139a4c3a028c3ef07ca574a01dc03304620144741871500a639fc3a089ad26da00ec73881950e6a3a4c2f2936e807700cc0288e7f00a608c47418715045a08bc7368741135a4db4a508e5d00e2127431b864503ca11dc01d88bd09da396402680650e0a1c247438e8f0bb216f471080c9109d0196028803304623a0c38a8e7f045e39b445e8e59009a00ec73c849d08ee13b43748053045a1d044d6936d2942397403889af25f211a442a885310a2079404080651d0e03245a78e2b16924e643708e8b04461cd43ad8ddf10163a4a064ce7f1d061c547348741135a4db4a508e5d117a39640828e79093a11dc27686e907ba0f943e08e8b090a0b7472a8e51011600bcaa6844b162901963e58064810339b4734885510a60f741f2845b1d32113458a8ff90dc1019642a90610f020a342828e51007e2fe201dc0330462014474186e900a61c5473b8b39135e26b472892f926da00ec03287051d0d019638a8855267200ec0008e8717f20a345384053806608c42728051806608c40f1853f28f601440ca870f28f1014624e805d03c600cc11890250072014445a936d116e4be4116822f1fae400442a885307ba0f940f2907309da06b49a29093212e1c2441887350dc2116ca73909880a300cc118854e8087214c4288735070e20ba019c0810086014c73280331f2a01441bb8f9880a33e8423884d510aa19241f8863f0c6e07940288fb526f61c247d894d10359014626a86e90072214c3898d5f117a26bc77e92f9068a0b6ca1585b327ce3ec2019c0531cca020411c804307de0f7438580331f3201447ce88e727b20a541de8d6480a3136c0ca872f1f5e52ec99d403380a2014c7328081008608f424e805d006613bca528f9c8067014c0218e651f42132402e8065006600d47548efd0a6616e47d88979138d019602980431cca3e84264805d032a27ec03d8fb507221cb44da933b1f5d014e02180c900a639d40328157898a39fa032c0c90086055c4d680531cea01a429740538192020411c8e690086055c4d692af28ae39542b180430e2e032404082391cd2055c4d692af28ae395410b835b10a6214474591bb00ca397402981d91d25014e0648e8b00a63a6404082391cd2055c4d692af23760004150804307de0f941648287137e1c5c11e8851100e219c422871b1b4606fc74387dd11ce39c2029c081047203247348157135a4abc8dd800105420ef41438e7f1362245c4d792f9107e3a3ca158e7100a63592143c0c9010208e402183bd1cfe12d41f783dd09a2135c7388e790e164f64af08d64842f085c9a382a10a5239d20abc0430e8203240ab8e7100861c5c25a873b0dca3a1c1b0822b9cf2081626b8e7e82af0a2402140c98086055c06484c900b61832064c157255e26b447b92f90086) (ReplayFast.packedGroup 6 0x119623c920085b70b6c3b390f2889b0c149d6439f9d8e542a1cec0b51d910e663b4854886c31e94166434b888256da1a3c66f2bd10b76189843b13810b6e90284c909aa484a146c3fd287d08fe20192cf1ca5070e21995ce814319dc050417da6921a8a0a6c6410d51044e2ab86ac819720144274051802a2d3a01cc897170900962278024805b1a1c33486a8804b11448f5401d881a247200ac46f08e201440438755029a11bc2388051010e044c16e8015107a20dc0be8865004a08c400e802d065a498425e924a805b0534028847108de47dc8de401d85b611bc2388051010e044c16e8015107a20dc0be8865004a08d40168881111e08c411f801d090e112c57195f12abe257c065402d829a0144238846f23f612f4901401d829a070c2b9846f003a177c1ab8a29141e28b432d8e530cea5522012c14d00a211c4237802d24c649848ee87e328da0d943908024805b12f4926924b23b21c7c3f1946d06ca009694788fa803b0a3443282dd029a0144016802508de3bfc00e84bd249a492c8db871f0fc600dcaa288e928e2204c40a85ef06b606048c9401d851a0c840a6847108de01443c2802d004a0074919926324c246f401c86f30fc6551447789cb0ff216cc0a0841328fa06041a38367142905f6237847100a2021c00a8837107a044c16e814d090e0d2c0be8039097a498c930839923ba08c41b091bc873311c4930946d06ca26ac47d9175264a0a341908399088a226a146c02d003a11bc23a828c82fb11bc2388051010e20dc41e82dd029a00b4012801d08ea48cc926924b073a46dc11891d90bc226ac2f185ef22e6464c0c0817d08724cbc146c28d02890e760a6846f08e20144043883d24960b74243803706c3551419688ef264a226c222839e86970054243889b08de11c40288087002a20dc41e811305ba0534222834b06b60e74497892d262a4abc1b08039097a498c930946d2a8a477411891bc86c311c4237923324964d1c8ec8231236e00dcaa2434b822606444ad846f08e201440438015106e00b401284e90309005616d846f08e200542948e19161a08fc1a581c3005a00941ad8361030a0d1c5be815315350d8621a91c70d2640521a5c47108de005408984e705b9044e238846f00a2021c421801502260b6a1a3c14d00a211c42379197097a464a16dc6cb0da6121c16d42dd829a0144238846f243a12f490a414d88de11c40288087090e131c269814d068e43bc1a58015000620f491d923905ba1f8c26984c708e211bc30a86170bc2475c11891b3006e1bd4aa2832d1f810d2e028846f08e2131c1a390ef029a121c440834b06c249dc51d43618c2a2cbc5be8887047e2e521a5c881146a49dc2278b28868f05341e38a3a829b11c423780510eaa021ea9a84c709ba134c91a4051838601440a687d1010e11c423784e5068b12e426290fe829b01440e18487029a0d1c5c7823f068a1e8c5bb8471005a009423791c7267a2a4c583818502a6431c25c90c4868f11c4237801500a2070c1a583470972131487f87c90f7a4404881885710ce44144199106869711c4237801500a2070c04387c90f7a3e7c893883310ce44aa1a3c47108de43e4268910f0f921ef4888911310ae219c88a8833222d0d1604387c91f3e20cc98b428d8bb219b409f414d88e211bc00a8051051a185430b87550226213c0a6884c851b01443aa808683870a34241414d8eaa1b4c3658025003a2224441814d0602092c12481c317022dcc8e68803261e4ac410641c38d9600748d39513081608320a6cb3510422c8a089c3c70786222450e408788e211bc874405188e211bc04381132a76448c41e884110660054878912b08e2443436c86d3005a00942748b7d0bde43240e18051224e1ec417490e7029a11340c09277165d070e0168025123238640c2411388e211bc04381c309721344887883d002a121c34f82dc810f121c36c86d30d961b741a380870c2a2e12043c087068a021c2418573068e070c2438b6f0db21b2c3c0912522521b4c36e846f08ea177c2ec81110c9e19b45c28b5f14d219d428d885710b2044a1a2c34516dd021e0e18479010e2d7a0a6c0e12359021e04391290386171485f847b0b661b4c23784712a76448c1a385e3005a007436e8361002a0d2c0a283c721e22124417835b22fa434c11d90e72aee05321a5c6d30dba0ef48788849105e0d6c232823b0696439c962814c88cb43c4894917d21a50d8604391290386171485f85c30b6e11ec2d986d308de11c4a9d91230de60d1c88684a1093e120c2b98e7b090e1b642328881108620dc1b0912b0fc617b416e934b133a2594239832109da434c0ef9545094e23a448089a50f621d7c89344ed847608c487390dd06ca513447d932508960e62253c6cb08ca077caa288e9134a1d7c3ae912725ca4492239c6cb005a00740a39297041a434c196917d10222be216dc6d905b5021e0e184790906121c043858516b1021e0e191290b8616dc2e2847908de11c4a9d91230de60d1c886849f090615cc73d8473094e19d4276801500064d2c4218361225626743f1896516be42fc2d98465005a007434792c90a6a19bc29b9125028e42e43ae8321010e13e449d893513220e7c0ea89f889db11bc238848308e6129c44084ed11021a3c96485351f3d13b636586d90f023e7a1a3c1c3068e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20e04184cd007f0f9401f410187624c3a075c2d300660912041c0331eca1bac0418f951ce2136c01b8100810739c40198f650c7e0f9426d8449202e35dc19c88ff2c1e03ac8e2405f843601a4019808300be20fc386405fa04a111c00a80331eca40a413883ef05a60f74148885510a6358c55887d900be1b82041c6370c921504169821b00d200cc11286ef06861c341a48083023e01fc04080452c59047e0418033099a0bbc7c0811f1ee1020e00a803307de0b4c1ee829110aa214c7ba905f04e214546ae8d69156e12dc3ec80830dc10d2600a86370c92150401983ef05a60f74148885510a61c3c37083491eea417c1388515156d0d260f38717088e3e7428a8b36868720fc03442ef8dde0114138950c844b418c84584cd107e0054845803310aa214c386909f044a1c3c38b86e103ce3eaa112c0331ef2011406490788437210c034410384e63a9203cc6370c8a1bf4416849680d301e482b8069210e131c74c406980d2426403c9057044a040c41d90b70bca421a081c069213201e482b822500663e2411b8fbb1d32271401b8961117e453a034c07920ae00cc7c486eb210e1314034954f216d01a603490ad00f2415c8438225098a1c540198f890dd620d439f90b5135e26b498a936d0a7252842428f271ea63bd40c3810506fe01ac0c085e3129a3a62034c07920ae421c2628715044a214c42880691f761cc4081837d106a20bc74c90b50bc62534a1789c682070054429885500f2415c84380691f764e6439881e7098a1ce411283950c7e191485b86050bca211440087f10ff61c1c6dc8e1d207216ec2df92e106120ec46ed4069898a00cc7c486eb00d2040c25590b6820701a40198f89098a1c543758103043626b41ad936d0a9101e603c908685731c1c029407980f242dc31f83e507d61914177903905723d4c30485e91aee3eec1c9836d0686376a15cc2ef20720ae41a1c4d31d310ae600a8079216e0bbc1a190990e522154429875105721b821a1c0331f1240e437b8045044a214c38984d1019222f49ab90b51e4e26bc1a48105030e4be42ff8195008e16cc9d3834285df0bbc3949099071201e417787370e523eec2408e9885df01e485b8367213200cc7c486eb0976357c4d79315044a3a6401b899709023eec0f3805304661c0c177448180663e2485b90990dd6357c01b848089770d9c84c838989ba3a621b3c01500f2089442a88530c7e191437e83270dc212cc00d8609291e18dc42092a1030e0d8e3aa8a3685731d545a54079844a0e5415c807921310ae615c8e98858b47242eb42b9a10e47247a980331f1200dc26e80592af108960198f8920263a64112836306ce426437583890976415c8e490871ea6137402c823d058a0e447dd89b5279e1cfc1258711057242b225dc03308923e221c4c84d06cf0d9c424801506ce42dc74c908700663e2401b885510a61bec1c486e102aa1cac82b8bd11f750e261b390b71d32404c843836300663e240f38fbb06ca275457e832b09a63c9c2e9903886cf005480980331f12215442983dd07d61c9c3a8883300061b8485a8353065a2b921b1c38906c60d9c82b8d7707ca0fac85091c910990e261b181e706ce415c029901300663e2474c80370df61bf485a90392a8a23c44aa81ad210d0d9e00a836303ce404c0198f8910aa0fbc42983dd07d60d9c84c872b0dc21bec37e86f929c608d485a84bb21523fbc148832d04e2350a1b3c0331f12112474c436386b600cc7c48e9907ca0fac7dd838b071247241b3422580663e2474c83e507d608941ad83631f760e240398367a0ae4d1c2ee88fc86c70884112d0131d322154429863f0c8a0d8c03a807120ae3d4c2b490b70c1e0d9c2f78ddb044a12ec26483270dfa42622b4c07520ae3a640198f8910aa214c39a83270ea2112484c4363802a0154011901310aa19241f8863f0c6e3eec2ec90b70ad2415c039937b1ea6421c3a8884f0e0e0d8c84c89df207115a62ec90b71f76404c74c88550c9218fc428849d0e4617b447e8e572a660a6c7a9806b1dea26a41568fef215a1cb43d887c50ad117b60198f891d3217761c88e85210d176680980331f123a6401b8fbb00aa24ca2ebc63f07ca003a2a4c72d10a6214441785e3095213140019098868740e485480331f120fbc32483dd0c6e3b4414b854904ee0d0a2eac54710ea4d722e8c40901364b722e2c3e707b20d422e1c26f0fc116de2ad8ea318c6073c66940b1802a029c0584579802a02b4a12455fa9a63062033c0150e0a019a044cc4d1a420224654455b8ab607440e98c5a8ab731040ea8cc88aaf095c2a6455581ba58122a7c8070aed0b3612b82e30599153621e930a8a6f1a341cd43a1885e0e8229ac2fb2aed14be059828e8a271674289452d8b2215aa295c8831a250e861d095528a530b9c250451b81c20b2a289c7530fb913b63aa87dc88b7103c3b142efa15209c47f74081806601fc1388fcc80a30fbc22d401589da01441778081002a0ce227cc897076e56fa276c59100a113a63fb917e841b083412544e78dd20114a9c439b81ba0e6a272d4072bbd129e44686aa88b700cc148405188b60142250c40f08b1127e06e93cc890710d42414487911e49da241c88f2b8511ee349838387064d6a23ac8891f790d8621f836088e71104293447190063ac2237c0b301f5) (ReplayFast.packedGroup 6 0x1d4419392b90bc6020c03c803d01de3ffa01ec83d09b200f42c28ffa807b00f42c28f9c807b00f42c29068807b016c01b803c8107020c07784d3205e40cc2f08f9481df41fc84185e11f4103ae00788530062215400a946300ed020e7ff8ff309a639b2040c03301023d847c0832f1df10206790832d06623c0203bc749293501660198f8306563c8a02ac0330495003e019803100d2091c31f83e500aa003c741805500ee14c40f3805320023d1402c80331eea00dc383803d212501560f38e8300e202048e4805320e60154269808280ab4004839805501074094383884a80ab00540198f750c7e0f94a90861d1e2a424c082870121162ae402a408180663dd474180372002411c02e807700fa22dc45a931526da55148499073106250f484b4077a08e14fc74140559d82011c01fc02f011623fa018c069043600c401f8e8300663dd4428803700aa3f5c22b87d5113641cc41c8695212e02048238551211e1c641198fa500b601dc45a92af04320ab40788ee88103017426394a280ab0b4c0758839212e03bc823907300663dd401b89fa807f015401f821b01d500fe02a82d3006201a4019883901de00fc7308e931cea1bac389808327e639fc4d685e526da4dba01fc03100aa0b4c0778081007d03be1f783e5262207ca041c1571ce9020626e84c920850156018821b00d202040418f8f1cd220e402a8fe907de18fc1f286451fa613746af89ad26da4d147e38d770c124c441bd91c4810700cc1078244810301a4018808100aa1f5441f8083020203bc38b84dd099200dc26a90432042154483e81031cce154c772410391ee4abc98a89ad26ce4f5c131891320f103be38b80690faa21547478e7f098a134473a8e7102064c544d793d71d0e1c0c07741038a723964027894f1d0e07dc0798e5082031c5c31f83e50e7e26bc4da93150722040447f800f00d63a3c29c8e59020a061c3dd85531ce9040602d9572810701a40188081010604041198fa0820313741198e64810718fc1f288ff0466399422485531f31020601988511eba115c3ea8f71113620e434a8083046602047ab408380661374730408180663e0c31f83e511fe398402d94a30aa63da202ac83f010100ee129876b26be23ca018c08300d2086c018803b00aa192431f82390ad9020e10d805f20be41cc26c8e8280f74e144a3405581063f5c7e6805501063f347eb80331eba1bac7c787170f1a1cfc4da8391135a4abc4d793151fae00cc7ae86eb1f1e392473480370d3601ec4cb838103f1020e31f863710a2115c3e18158810300cc37586e71f01017e11584db09ba416a01dc031043601a402f803b0f86019201dc63f07ca3f5c7e6803b00aa23fa01dc63f07ca158c2fd803b06f6003a02fc21b006208ccaa580331eba077c7ef8fd70e221bac7e6805f03ce014ca7d8e69135e4c54040803703f23f0c38387031fc63f6c3ec875b169a4bc2040c0331eba1bac02295390a2a3f6c3808fe30c963f4a02fc2331fae3f3402ac4db1cd100ee7eb8fcd09823f1a018c055043601a401980830102017c01d807f1eea3de47308f6900ba26f401894a48077040401d8741135e26b498a936d132e000401b93391ce9040682f908b1d06411c37884c3045d017e169805f10aa1c0c3c187b52a950206169805f00662154040870312a21e0c3da810100fe39847b48ea52c463df2080c26f1d8239442248eb681030b4c0198081035a04047bc908b0892412a080c1ad0206012c01982711eea3da402e94a48107015410d80690066020c08081ad023e3dd4138908a835b00cc73082711d0d047e16980690436015404181010102136c11c80fc8103020483141018066047c080807f1cf21bac01b8997262a26bc39d87130359040608f82d300be020c0f180eb0e6e01d4080829b040a4e320f1c2d309b6358ca3287d8823f047c04180331eea422c74186f1006e4d9c47488ed255e248448b82d9053608942829481211e158c3978ee904aa078a112c01500960b4c02f83dd092e125436686c5044a3ba4037808b19360302112c29b053e078e7d280750201047e04182d300be192431b85470206047c82f908b1d8214646b489b90fb1047e041811f02060b4c01981e309b60812081c033044a040c7bc422584e209bc76241e39372078a08fc49d05a600cc03f8e791d7655f42e188e905364abc08f8f9d03e701d439b8100823f016c142408385a6017c019885510a61c0c3c1878929d6091202fc03307de0f74147895100a1015610d803301063dd482f90250dee017c1318e83099e2b14117805500ae016402d90471dd23d147d2837b0531017e10d8083204a417c02f84cb20e5017e10d8083204a00cc7ba905f00be215408f81f30f1214144a98e5a83e7086c83980331eea1bdc0228e4d0c6e214432287010ef25874849942b0b7a255c7318e171c4622b4132826d1a2607e44ed832911e6109c1d88dd8823f41cc42a86370c8a1e0c83d961d212616f4710408380be01a40198855010601fc80d8045023e419c38881f3088e139c28287890e0241a4064905a83e700cc03f901b008a098c4cb9315135e111ca0d411fa03600cc03f88550f6a39e426a811f04c61b1c83d850520d2396c97c89af1ce606b641c906a823f13543da803300fe011442a81f3132e1414478878112aa1c0483481ad20b5)) (q (ReplayFast.packedGroup 6 0x39e00a904881cb005474d40cd802a20aa064c01501cd020e00a87b68103005449f407d802a326a03cc0150f7d01de00a8a6080eb00549e54069802a1e6a032c0152c31017e00a930480b70054b104059802a4c1a02bc0152b49015600a930080a700543cc4045802a4ed2021c0150dc100be00a802e80831a2c44f403f85e20b2a01ec0ed036d00de2d180318cb6172a007c04500fa079c0078739006200dc0298707109600dc01e82c4806f005401b8045007a01f40f3800f0e7200c401988550c92214c31f86370c8a00fca3b87150082010c19080550e6a1b8437193f3135a4db44a68e6080ab191432480330c7e18dca3b804110a6212c38388050b66537c30d404380fa00dc01f86450c9200cc31f863728ee0104018800f008a00f439c83dd07d6010c40386051b723eb44254043802a01f401b803f0c8a1924019863f0c6e51dc020800f007a079c42a88531f061cd437086e30945010601985e30bca179c7c180431e5500fe00a8031001e01f4022803d03ce00cc42a885307ba18fc42883eb0c8a1bac01f87070ba61b841a8870f0e6a1cfc30289af262a01546df8db903f2088c0208da710223c8a02ac015001e1bac018807d007a214c42a81e7008a00fc38386e10ba61cd401b80552a9e3fdc1958f0880ab0164806403f802a003c018807d008a079c39c885510a600fc38186e10e6a212a01fc031001e1bac03e8037007a1ce401f90052096427c38a93f3065a26bc4d6931526da212c0fc94a100023d2425485e3008500fe00a8031001e1bac03e8037008a00f40f3863f07ca015402d80810e2a4fcc02789af135a26d498a936d072207dca5080571d5e3ccc0388105007d015e1968e851d1d015601983eb07ba00c41a9803d006636f45a38bf4806f011401e800f006200cc7b88fff0dd6015482193f3135e4c549ac8f110ba641fcaa280371cfd015600780331ee200c47ff8e4b008a00f403e81e70e720f7442883eb00a635dc381870720f20d4c83f80771b7e21644258829100e47248e28da71e82073416f842706be33bc6a1826915a1011601e807d03ce003c01880552042017c02994cf00663dc402286eb25f24c5472d80cd03f2015c03b405f80663dc4375885320863a049f9832100ee26bc97c9315032a396c06685b3100a015e380876f20f1015601e800f006201a402a80570dd6017c80b93f3136a0e447428e7080bf017c7fb83771cd9017e375861d00ca0ddc828805f008a1bac42992f9262a065472d80cd03f216cc19088050e021dbc82540658dd6214c73a8e8f1d024fcc19089af25f24c540ca8e5b019a16cc40287010ede3a1a02fc9af1abe20c482940578066192431f86370c8a3d94a3b86e90066050c7304055807a003c02a80331f66398202ac07d007a003c018806900aa00540f3805300be1b8c6bb8739006618fc3228741135e26d497c931507224d640328075008a06549b880cd03f214143b7943704c63284363870d1d0e3c6441886090a7a30840b7816300ae04b48e280e51dd901d6738823d18423cdc0b4833880cb01d46bb873705d64c3c32281790671017e3718ff3008a017c3e687d50f8640147fd90090a2a1c44a9c405f808a1b8c03290090e220324a259539201626bc3809315200a1dbc0664055801e1ce40188054807b01f40078031007a017c26e84d11ce1017e15e84470aa201e404186e700663dc4810907d008a1c44a839544807b01a4018800f00fa01e404181e7007a03ac029870320f200cc7b8805f1cfe154401b907d2a8a1c4498c93d681d71384821403d89ba131473a84dd007a017c2a88e8a807b079c029870309ba3a1c38884dd00f2020c3f8803307d60f741a986e70eb6017c7308553065a39549eb89af135a4c544df81f703ea53b472882631cd214cc3ea803c8107020c0f384dd0992135483f904305724082041c1e71cfe3a3c26284d11cea0ae4738407d801e1ce40188033048d01e67ff84dd1cd901de7ff832d20fd016e828832d1fed00f66a3876f1b85003e007806901d600c401e823500b620f4747405b9cca00cc7308e6d10aa214c1ee83e507d61fc4196835300b620dc749405b802a201c1b2838b15ba01da01ec00f01d601a40188235006600f47b8807d00f2016c7c0407d80663d5c7b083ef07ca0fac26c84d3098e01fc7b28f690aa6154437e883702aa3b541688f7d07163e0c15683651591016e0198f5700b63d84324863f0c6e19141618f650dfa01f4a3b9483106e3e0a03ec0331eae3d841f283eb106e05541c58f8306ca2bf201ec00f01d601a40188235006e00f403c8837020601f480680ef1f6901f601b8083106e040c1f583e5071600cc1ee835300fa3ffc7d0832d06ca369a03ec72900660fac1ee835300fa040419689d48207402c7d8853b215d04067d8832d0c3a2b947ca86fd02a901f601b87d320163e4402d8101116e01f2080c01510aa214c97c942b1fe61bf45a586e0810700dc0418fff20fe410caa2805d2721020e01b80831fee3e440de9446810700dc04190511f3203beaa288eb229d020e01b805d1d0a22dc45a931526da5514a1e8837215d01e6007883d00d100f600780eb00d200c411a803d107a00dc03c8fff20fe410caa2805d15b101e601b84c720a23fdc7cc954500b62b6201ec00f01d601a40188729107a08d442a8853106e) (q (ReplayFast.packedGroup 6 0x7540898ad288ab02dc7d1444987aa257a1f1c4150a5d05ee1e3817a85df0bbc59542ab8db61b340f481e5051e0aaca9e43d3877a0d221c9c309272d0d9e196819a829b28640a689fc8337066c50c432986ce00e216fc39706120cda0cec8831545044e22282df0652044c0a083d508aa0672194c4450651044e0ce81cf07a6111416f83bf25d6044a1b1c09508010d3617e80fa829b073c500411388921a140ce8023005622348228113030a0d8c1c98449111a1a140ce811306c6111416f904510a207941df8b65029a00ac01181850d9a006c0e78581031a2a241f195a909360d347e8414da5a618e40a64363888a0b7c0158023111a1a14822818506c60efc0c8436387aa11141b182de8227112444691c702264f3222bc3a31d4111560e7895f140111260ce81cf07a61b6c36a9589250e111e3d883ef81be0fae2c793f887c70e54011802b030a06421e9d589152d0e4e0e78a010d0e07220cec19d14ca56240cd4389900e500a1bfc6872b550d8e1de814086530ef416f428d878e0b9a0eec3bf109106760f28b4714c900ee1968029007200ec16f819b93fa0754518403b877a0d8a014c01b004600a401d83bd08263ca40de88730eaa20f40ce89c30896066c915419d938648440cdc37f140900ee01c82df0652282c1b183950762079c0ee81e5142228144fb8a3108360c240e9865514020ddc50482d5049e4dd41468945128e1fd43f988f313ba066c0ce8f8b1eb200ec0f7821086c70d8c794437b8caa11d21bbc1e703d210f41bb432987ee0fe4552429d8cee21ba138cac105aa2caa01cc1eb03ca0dec1ea803907720d4c9d0838880730dec217803905422c2201cc27100720dec218843508320a845c88ad7069206645608af30612100c36d86d50d9a1b7c127894113ce0a745c242a187860b9a14ec65511062912138c37b08660f0c7948755152d00e61bd8435065200e4abb8a3c80730ca41bd80392aee10c450440398072220c1c98679065219541bd842f08661064011802b07a621b4aef83e32aee05ec508840303ce0c2413891d306da4632138c19903ce0794150829d235225044f38a0504e221821f1c32907c50f4e1c9832907a60f8eabb8a0a87a70dec21783d32aee28421e9c9ed03320dec20c8309270a55dc5024393865200e432a837b086210bc21a84330832079c0f28a6d14ea2a7453c8a73080e19dc4418309049e2a5c1c989db0a562184542876907a621bc4f693851f0a09c47f543d38f1a3ff21c9c9e911e621bc7f582a11f6d0ca61bd8433112e2a5c44b8ac1112e2bcc44b837b086a1fdc5c8832916d50e4612793768653225c1bd842f161206641bd8897110210c456b8309080e10641f283e3049e4e1447989ed13b62a8c194857116f100e61a486db0daa1b3436f803924cd0e2e46d928c87130ed4794438386fe2b021c0c59b0f0d0dfe3b78b5a86f71abc9de845528c50dde06e82c686cf07a40f5840d2a7a53dc1f94351948234e452e4349abae0b7a198c88d06910b7e1988a1905be56141988a0b0d9a006c01586df027e27f40e78a010d0e0d2493f8a3d100a2894442811709d1056e41f883d02b50d26011802b0d0e0e0a1a1c6db0d9a4a5c20a87812a790cc61e3819306b2006c01586650cd2051a196c3c728c50ca65608d1316b50c9e1d88f0685df22145c842e78eaa3ca216fc895146d050600d802b03d607941a983511006050216cc1fd04810b46035807321a10b161a290f885871a2425683d2850311c48e08b64803f007c00b82808573196c49e4247847232246ea81cf1a0508f64468685104208f4ad686ad0c66091a11cd5d51bd208e46ea888905720b0c6d4943918190b0e15c95d51bd208e46ea8c0d1b0a379472989e512da074c681940d12e637b42b9858b0cee4d2c6ef42b996120ae46818c0d015a028c08082bd81be51ba15cd5d51bd208e40e98dd4853f1a14253428b85aa4dd2140c6870202035c0e34239a4ce0a2c4ad8d03053637b42168239181a36546f2828116120f1414f857303260644af88123029636a472989db11be27a40e095df01861e342b580f700e615e214fcc0d053637b46ca8de525aa378c32c895b1a0608e4140829f287226ec6d486331ca6276c4f289e912da2b44351934b100e18446ef94031bcd0a7e60692d51bc6256c68182391b2a3794140809501663534689876f2b4e278c308861712d6379c6ef852108ee162c7cd429b911e499a14cd59912c90a2e44c8de8850b10c4173929e84db10c41364281881e220422e84351bda220c6f488812b090056068801484eb4a8c7f8807c84db0f0c29442698b5a05cc304425b895a55b2033c257058e4b44033828e84ab0efc0c642478aa2181211ec68b10ed08e633c8de90cfe568c6f642358f5a1ea4021423385020a2c1f9422faa8a1f8c4749471102d08ae347934c8117022c0238014844b4a8c10dc3d5036d08664118a58840b1d84397804283f3108433d88710bed07de411933e821b2144220810c8177123405d854283eb168c33a85f283e705840b580b083c71a3c28087a90ad9005600a827483bf005478741bd802a531a0d6c01504b5065600a8f7682f300549b24175802a3bba0acc01528e9055e00a8efa82ab005478b4143802a1fea08fc01502e9040e00a901e8203005446840ef802a4e1a075c01520b9) (ReplayFast.packedGroup 6 0x56245a6437786ee0e0eac48a3886ef184cac4944916f50d9eac48b6c86a35754ac48a99039e299a13ac2752add0d3e0a582bc869319fc4b24343aa5a1722067c669019d0bbe236846b0cf64e3c55142a18b36505a0fcc2a1281a07e2150c2a105dd07e615081f905df166454c41f983f216645c941f9857a052c06f94130b360bbc236846907de26343c684ad0b322c2c5bd881103f10cc613a89830be50cb6689876f0653278c4b5852485df161c9f0859916590bae34386690d550b9e2368469102217da155c4ad29123f82150c59905420aaa172c46d08d6197c4b289db1a262b0a155c59b27c22cb2150c1cf1eb619a42cc8a66853f4de4317428d8d1e21aa073c0e70d1219b40cf85a50c0a500c258800f27a61404281801a84eb11ac236893c846b10dcafc4205882a02cc172406f80de4ae20f9c15529ba024a0f4c12302a907660ec833883cf059cb02818901a2035c02d413f805e04fc0a280a927d5008e20a81b68037008c00d41e5804613820efc023099906b60118494802b008c00a408b8046022a00fc023003d066e01181f282f3008c102415b804608d20abc02304e9055601185788163008c05841418046077a08fc0230359044e01181788207008c0ab410180460552077c023023d03ae011810281cb008c08040cd804603ba064c02301c9020e01180cc8103008c064407d8046020a03cc023010101de011807c80eb008c03c4069804601da032c02300e90186011806880bf008c032405b8046017a02cc02300b5015e011805880ab008c02b405380460152028c02300a5010e0118042805f008c017403b98062f2c16a8bde807306c40d983d5005718c40e4402380c207a402881e507c6008c0a08039281a1a5403080eb007601841968a18805310ac955402382820144011806103ce07941e98240804700e4011802b164a056c0898029110211ec075402980c207a40f283e30051056e01c80610686056c01d41418336163c0288141033619a414f419b8336014401c834e84e31e8c3ee419b80c20cb20a0c0510282066c08980390b1a0d3a0cdc14100a200e403082e7112a0f1c1a7414180c20504028414d8b2603fa0a0c34300720bbc01d8b2a8073018401c82a10685044e030828c80a301840288113065a0532089c0610072103415082aa80a301840f381e5022600e42198329081a117c02882ab0f8e0912089c06106ee044c565832d03360cc41a4837f07a60504173841105de09c41e182ea82270184222811306cd0d3e2978a8f069e28c212fc41310e50186181806104be0bfc44086ad02b5097e030858f05fe056e36d86d50d9a1b7c12f8b8480c3056c03082ff06061b6c36682f505d21e0c1a98e5f0b0a1b5436f819b06a2512481880df281a20bc1f641eb816a19bc34880cf81be0892030c30302b60bfc22380612b0a07ac59540618db61b5436681e703d207940dd80df039650344af87b107aa1e04030838301660a5a030d1e722d24a2c030871d055a033a223c2ff02b60c0c36d86d50d9a079c22380df281a257c21e87b105ea1e0c1c1847123ce45a4156928a888f0bfc299415b85ea0bfc1818b2b05fe056c36686db06061e0c1a98113113650341a843538b0a02d47e2415b85fe0c0c5958303088e056c0f5c6db0daa1b3436f8a9703a62e120adc3030a6222340f581e50a52104c1de815b06a5111e36d86d503965034223889a8a630c0c29980df05ea14c408993cd113514ce17a853102260d42298c2d307860ba4175452f869e2802294c34911350fb636d86d50d2224643d8946a87872aac528809b16310bae5658aab1632093c203876f27ee344a16bc4071a261dbca2742c18d2251aa12fc889165503ae0758b8a828305041a4417b8f463dfa0a1c6552a92394a075c88911062cc200dc1430035039e2d28689095e0b5a004c7a70eaa0bac00480e7107216443ee40e9843e03a2073c2eb0eaa039c2c8918081cf1e9c17580e10eaa3ca4004881b0b2216943f7961d01cd006e336805925410026175875503961e9c2d286892852006c42a83ed0eea140412f87690012193433680eb109a212c99988970f96092420b856d043a0b043f483f281d719b433283c707860de200dc1cb0d1250a42d28605096214a417587a70056006c17380eb02f514a62d286890c0a12bc25894290eaa072c0a1884b108a0f1c1e183b1112a4c34950866d06f100162d380048a331d448a242e585ca4b4210dc1c7038a18c410d44e98032005c0c044e785ea5652270c1a300ae0f6a26ac111035513364458f630766208c3cb879d02862122075c43701d507d630881f4846700cc119410d8d26043205dc66f0175132633085d08387102c0e14345898e0d1222ac43709910c0617e845485430c0415042698d1a09a216ec3a705b90f3e33f8ef6854b08e46444219911a0862028c3dd00a109de1ff890484cf09dc1334211855a0a920f0c1e104210a9e21182a687970f2c1e7405585d20152075d07701d5039e34480e6868304cc1a041ad81ca06b2264c2e9281112ee37c936081030e9c04044ab9c4a538219ec033067912a61df939a894f0ecc8e644a387763dea041c88b010512562c2857129de06940d184b1016200bc248936a891b13ec2c287a0890b169412d44818d12424223ac435111e149a00ad41d002a4f32238ca491596)))) (q (q (ReplayFast.packedGroup 6 0x195444481d3153e04f45b883c315ee095451f43d385fa11ba12ac169025e095209ed60f161e14dc56d83fd03f22e34444813d28a22bdc56383970757344c16a92be871b07e45c6810d25aa2ccc0e981eb153d0cc62d681730252527213ac79d0081055e44081f914be22244418a5314d640b4533410d82ae294c08689fe82af07e452f81d31486002c52d944913fd0436af58a66801711a400584b114a609d4521838d021a29aca1d93cd02960cc444790550ac6471a086c38d001609d45218157021a40c4527438d801612c452981f914be220c2388a6a84eb002c2588a5309c207e452f867502ae06641d58a6b07a609d41e2814b02a6201c527842f071a0f5c1d6889714cd0eae00584b114a610d40cc84e103f2297c33a81570662052c0a98a4f075609d4403838d07ae223c86d4331801613840fc8a5f0cea0cc2258c00b03f2297c0e9800b1486503400581f914be055c5358887021a290c52781670961138600581f90caa297a1d0c46708d60ca49c4410d8cf611b42348811209a2a8a005c10d02ae002c6ca9309036a36141eb83d5015a028c0c383a1092b07e432a84e0874302540fc846708da11ac1d08b5715222afc0cc867d0ede25944b4852487430254236846b0cea15240cc81d312ca25a41e842e582c205ac0aa418791ea020407281c48017055c08682e5001500ae0fc83a116ce19645ab400b8016193c31086250caa4aec24a400b8016048c096811108ce11b4235802b0b9225dc4be897f130225ac4598187012a02cc2998a870a6229ba299c0b3014602540fc808101ca52b42a483d10aa22d5a0c3c12f024604b408881f90a662a44578854104360dcc3fb8b05030e220416f8b3d164d14ce0978123025a044423481f50296086c29d8889110629f42418a9e8437020410d402b83f22d9c54580810a824f34581853316e2204429c400b83f211b4234800b16ce2a2c5a98675005602140d88039163a10540a58889157617cc4c38d12805702b4051802b0a91002e0fc800b16ae2a442b480ad014615440158b268ad307e4233846d287206c457884150fee2afc2a9c5c726fa345a2a8c1f908ce11ac04a80ad014602cc0728abf039a1dbc56a8525121236aa005c00b0cea11b42348549287206c420a8551130617cc0a5803914fa29dc44483728aa3119c23682b713ba171c3fb8aeb15c22a9c4448d128a93025405680a301660cb407282bc8a8f119c235876f0a4a25ac4f18d130a562224599432d88ce11ac53e8a6f150e2224196400b88ce11b4234846b296602143188095015a028c059802b14de2a1c3b7852512d225ac4c089e328b614ac403800b153d00ae072802a85cb055c08682e4874319443298b5285cb19f40cc81f908ce11b423582e5257650e44eb864f012a259413a833112d2276c403814b02a60e841e881d3157e14c45ab43d188ce11ac556853116350e861d0927716023cd455442e58cfa0664233846d08d6125432a83d112ca0cc4207897713b6054c2a385c9053e044456f8aeb03620eb4af580b311020b922a3c40f15da100c58190db08b6220418282f92156218224ac1f916ce0a7c578410d82ae07e433789cf25aa02d495d83470c56048c2668495152204345b38af103320a7a24ac111092a29f4444853a899b06dc1ea8081038a08940b284cd01c91506b02853d01a200ba29dc46d151600c453b44958cea0f460cc81d307a1048609881b50c5604821e8cb1d053e2b82090cd8507ae02ac47a80e5005e0f5409081c486e7196c1e1410d8cde07e433d867d171a2a449e684fb0c560434040429f88ce11b4235865b0fee0a7a0dec0e52875055e0fc8a3313fe19540fc8a330cea178c236846908d614ec403945b1306150451f893d0332280c0ab88811112125450d415788d611b44c1893d0332280c220869307a20f241e6898912562774403854702963fc40de8a271c4a055c5068a1b132a504c50941bd90be1fc40a58807078628344118a131db213a41b98395037915060fc8a330a76201c44185388a7707e4519846908da14eca2d89830cea11ac840893c8a77178c29d8a3f0a92284c2a0817f051b1104146454183f228cc33a846d08d2151c2f981530a81152629d8a3f08760a322a3c46d08d6260c49e81990a8350ec501428d851a28e229dc8110a76284a29fc1d3140514ee0fc8a330a76286c0e99413140507ce29e84390cda071495181710c7a05540f985288a7b035cad9453b881e0eb444b8a388a7319d4236846928b609d445783cd2bdd14ce4418b708a631dbc292452f834a4f32294c0572715138632f8b56899b18f40f941a581ae06920abc40f0866055a258ca43149e1a4406f94be805710cc01594b289331944233846d010a044444185c909321a8a24ac1c304fd11ee18292fa88e3408c5334447a0462dea1f7c46d08d619ec4b243ed8cb6172213ac46d08d209d21e9c67b06610e0e4ad8a8686cf2d4c6ca8a2286a3119c235865f24a6344a0fcd5d703f25624596433188da11a419841a581a2015c1a3405b89f64f4c2d281a50346016c0b684b127e1016e02d802f0922176a100c20113d907e6ac481f90b2a2d720fcd5a32ab60d9cac4835103f21a1c1c192b30cb22e4c585888507862bd4af983bf14ce065c17792eb16f50f0e233846d1ca60dde3fb937e83f30d441b381f906ee) (q (ReplayFast.packedGroup 6 0xa5ea1c81990caa0a5c1b38a6f14ee0e8620a95c706a10d9e30884412b6e2bbc5bd888b00fa1fdc38390b0852f361455d8a8b082a0a5ca1d81b104b204b40724357877e0d5a1a8c46708da1fdc729832da6fa17320edcaef15ea2084445884482431c1c24d94cb100902ae4458b6c8047008c055834b024219e423a8a7c82430d2c345865508ce11b42358475163a2c6c53e866f252e53fc0cc8aad15c2259441084070fee25dc4ed85cd10be0444440887b252902ae0118b61166619bc31592f5296602ac09183c5021b57dc0174023821a120c5bf861116e100460058011004604840ed86150c22220c34e832d06a2074c1b383830056061c59d8abb01660bf41c4c59d01fd061e98481b51b0a29bc1eb83d5015a028c0c3436791060d9c1c1cb53150e0dce22481b486cf00ac561945116d90cb66ca832d16d90d4658e8b1b261200ac556432d9b2a0d9c01588970a6a2aea0edc6111106289c511869d0056076a090c0230c2a184496a80b5065a04840e98b1d1b0a286a196c87307aa02d414f8a27144206942c990a3269d0a7e1a380b50cde0a7a090c1211b0a280a011c02316aa4b5405a8b21065a074c546432d8cde524c515829f8c56048c26640238d3a220c33b865508da11ac0158abd00460a7c4ed402391061a740158abd082a1954233846b065a147c04a8023036219b45b18e53145604bc577432d8caa19dc441869d00562af4236846b12d20a7e4b28199053e2a32194c46708da11ac28e896b13c61acc430429fa8a202cc5b18617167e162c4b94121951a1844545410d9642184458e40118022220c33b8655033e11b4235810d1b2a06d49848d851e8e0f541fa83dd012a1fc4adb885f13b625940cc857106590436008810d0072220c33b865502420a7c155c12f062a50e40c5816d02a90a7e44186770caa11b4235814112ca276c7298ae103a629da0a0c46708da066453b8e530fee27844bd85cd02770444976412188da11ac090813b12ca066409ed5eb153104ee4ed8e532bd62bd2090c3b72be100e601c9601025a048c040410d80220ca458e81d328922a2a04ec86d10de201c3c682aa811f1a342d2866d033e071c951822500be0f940474013849e00a2008c8830016004c511869d0022281c015c76f06a10046005869d0026288c44186770caa119c008800708da1afc234846b04c610547279451016606c43198a270222185c510802b12d225dc28f851d0b9a02743b488c1147226bc17e859d0ea6531407d87d90ac64962015c46d08d627a44b283cd071221b2009d2d5143607ac29f400b8016043409e8013005604ec09081412b22281a0a0c13b068e04845118655110619dc236846908d614acad389db0aea259451084ad207d04861a38655110619dc236846b007204840cc81d312ca276c0a083f5082a103c4308aad0ede2c6a0a0c8830072048432a846b08da19dc0cc893d13da577c3c68965133a1a8c4ed896903a60d1c94a81b1036a18d404a80b307a205045a9837315d613e45ae41418ae614ac2ba8fe1156504861a38655110605040d88095016604841964141868e103c209844714ee0dcc545403982d256dcb00803907be0f5406b929528be055209dc8830cee04440a0813b009e0e841c1837309c20664237812f02460a7c53b446f941a280c198868d0102071c951817700be0f840aa95dc874319b4095813108dd04ee08883a1070619b4737812b027611be50d81d314060fb63468081038e11ec11243a188ce40742704383963a289c0e9812d02462a2c14fc0812c01050608886550cee11b423592d5024206644b284e113b60d9c2958141053e289c194d5eb16d90a7e73781da82834b542dc804f02823d1c0edd451140d050696a849b2af62aec38182f901660a4a090c65508ce11ac96a8121010a025405980ad0281048696a865508ce11ac0908095008e02cc0a0c0a302822a1c537876f065214aa090d2d5070626ec3368111110619dc234895b151612641f684e10aea25ec1e4833913c212b44078eb28057220c432802b16aa076c577837316c628ac32a8d95261204846c241db90ca19dc441802b16aa1954236846b03b62a340cc89651456276c4eb852b1579076e4ad8655145650e44eb8121812a151c55e402b945600ac54694ff15de0dcc0908b628057074c96a8b20802704f408681f91466004c59381f9110a11c45ab84950056046c2b48d8516cd046e0fc8095016612c41d0402b83f204bc098846e802707e4086813d00162dd45198013000e11146a28d9515222d9c0cc867f03b64b54472802b11960a7c08d453982960f3a1a1c3fd110a10840fc82d508a6251c4ee8d1303d62d5a015c1f908ce11b42358b6700560d0a299c1f9072e28cc9598b048a63259455f89690a611386236846b0cb654b41f6c46708da0fb2258c76f157d11ee051805e888f19b432a94510366025419643c3886a224c23d413d801604f41e184b1088e2c82258c4752c122cb21e1c1f907860e345ba447183f2273ca7f846f96ce0dcc57843c383a611bca0683c288df2a347718b7a8787582454c438dac122e1a09ec00b021a2dfc1c68b6103f22e3432a846708da11ac09e8b3312b62a7c0cc867912ce18bc4b5897b078626ec042866d022217245b843c383f22e3432a846708d6025405985250ede2b1a09ec1f9171a) (ReplayFast.packedGroup 6 0x1d4c95c411fa62e1e8c40c881f00ca047c3a587d682af223497f413d85f6225c962411b82aa4c9a02dc1fb168d001e003805b03aa11b4235813d0236055c50d8b330cee585c4c182bd01be5814a24814b16420b9c57d415792b6046e003805b03aa074408d413d800e016c0ea81d1281a29f42438a02823729f409e8a02810708ac28c808281c70efc4018755109d02a634880df0b0a51aa02dc1f91466001c33181f9030e2d5c0ab811b000e038c59380a9171a10840cb846d08d6258c4f9886f0f1a016c5488b870d22037ca34405b83f2038c02d418783f2001c0718b27030e073c548418783f2001c0548b8d032e19840ab941328922c141778b7482af07e40718b27015222145c6411b83f202a45c6867f0cf62a44a248b7481c707e451995eb170d02a6a0681f9152207e414d805b964e073c003400b8cd6016a003c1f9000e297c236846b02362d9c0718a910332196c0548b750cfa28cc4b289db00162e340d9888105de394c5828af100470eccaf8400b88d611b40fc800701c62a440cc811b16ce02a45ba867d057223840058a330c262d140de8b870ea607dc5828d830186061c01140bb8cde02ea054c00703f228cc054888103f2001c08d8b670cb6038c5488a5f035e2e340ab89db1ca60aac57841bd83f2001c4458b86815307e40038a33015206ce0fc800702362d9c32d80e315220664236846b0cfe055c15c89db13da06cc59383fd110a394c42f8ad115e21fc440381dc836707e40039577060a2e1a0d7c1f9000e0e3205dc593033e13ec34482c30176193406a80db0b5a00ba0abc19908da11ac1a440e383f2001c08d8b6714be055c32d80e3164e0ff40d781b3292606c43188b5707aa105420992a3157e2bc4061876f0fee14cc43189db121a0e6c56a841d05aa0d0c127823f05662e344408eb8835f07e400380e3164e297c08d8b67022206bc2208b8d037a2bc40978a32835f04440fc800702362d9c52f81570cb606bc1a88af1082604a409c81b70c62020495141af83f2001c0718b27110222145c68f55170d038e00381f914be055c08d8b67086602144dd863125463fc407188812681038e088865b03f2001c52f835115e2038c080415783f2001c08d8b6714be055c08881af03862c9c219865b14664aecae18af111020d420e1c1f9000e28cc0fc800714be055c0d7811102362d9c233846d25762bc434892b3160a196c3fb85cd23da0b7a0dec65b110a0d420abc1f9000e297c0ab834716ad055e00381f914be025408d8b6702ae02cc55f41578cb607e4233846b0ede14944b7896b1216278c6898d1711021fdc57881c3164e36ac4428ad5171a1a945c3411b83f2001c52f846708d619b40ab81bd152252cc593945103660d1c55f809516ae12543b7811b0a4a22144b78b8d1216127c6d58ad4837b07e40038a3303f2001c52f81b507aa36146ca8b270332273c0c38b57092a19f433f811b16ea2e344408526830f02540fc800714be119c236846b016a02cc5ab84950a61055e00381f914be04c451940a9970e58245c640078caa001a008c57f1dad003696582de800f001c0088156800f004453380110152002c0038a570c2a296ca2495eb1486074c5294007800e00440cc8a430b12037ca6140078022050452d8675015211b423595eb14a6001c445806d14d629341f782ef080624f44ed8a4f10be27b41d987f121120282003c7530016162425a869d001a001c35f86b72242558c93a4141895a409a055c5a5058613ec245808b269d02a600889fe8057562c3d040238b3a03da00ec617067100460058011003a008c0158a3f144e11d43088a2a8057008c51f8a1b144e1844515853f10420a32011c69f0046103c712846708d21a7451f8475111e28ac13f83ad0c2a0ce45018a1302fe054c8ca919909be4672011c69d147e286c0e98a0328a214bc503802b144500760088655001611b423586970d3e007401189db12ca066405580a929fe061c14f814081571954235846d00161a5c008802313b625940cc801d0b6602aa011c01d0d3e19540118d95036a04c41fa885f0fe23d1c0de8b1b16423b4c30a8b12837b008c2d9801d03a602ae4e783828047007434f802303a602a4a7f81871ca602ac57b4187853e2a2a055c6111ca62bbc1a58a7681532d845438b53069618445aa401d8d3a1a7c34b865508ce11b4235850500560ca43b483cd015602a44b289690a3e02546c294392af60d9c1d0801d0c22394c5778aa70a4e10547c940a981561a5c34f869d079a19541948769005614140cc818707a209540cc81872af61a7c14b804b0152126c37e81db037a2a2a0edc6550d3e0f2442f87f10c22394c0ed812f06ad0f4655d8ac714de18441a58abc81571a5c34f869d079a1954233846d08d60f4404a851f12d225ac4b286b310be1fc49798199015609565b88a9f0c22394c5bf825515ed02ae2339035074204bc78185c101550e860558e5307410f4634b869f0d3a0f3432a802b08ce3614a1c8367003a185c7298ae715ea0e842ce9244803b361455d8b6d082a00740d88b1d025a074c5458015888200521e6c65506521da4015850508ce11b423589db13c625944b5851f012a3614a1c8367052e40d40558467206a19541d08351022206c4445841515850e864458af4852f3614abd829686cf2dc457b83a1158d))) (q (ReplayFast.packedGroup 6 0x2774295424381c213420dfc02105da0384625411d8862095c6e64021848611d401040e7977607445d240218042171c61540218042171c5f640218486256c2e38c3f110610ac33b85e5033e171c1218bc3004215cc2ba833901ce15444ed88df13d221bc436878d100e147c08e40e785f25182010c5c7085619dc2f28695004215445ec89db2b4e27a4436880701ce16f481b40218b8e19dc12185e5081e1a5417c8e4f016651443198085186205740df8bff0042050c986825b206d06fe05980851c9e18d417c8fe707720e7c09484a1037e0f84acf8587005d179612185c712b617865d585dd83a22f0a2eccb9d03a22eca224c6170285047634484ad1fc204749e484488baf2eb40e88bc48893190c06192890891174e44092668ba3077447045cb881a0be40ae45c7ab96090a2e1cd1319ad170633b8d368b7f344c66a45bd8b1602722ddc7930fb116b617f815c8b130bfc90745478812151a234c1fd08d203fa2a8cd1317b1118e17f929e87db10ac5d8424384860fb42a885731112074c0ea8be517762e94a0980df04360af4603808f17ee05cc0bb8c25273a055416980fa8237006408d43ed8a0a0fb20bcc6d102f1115e2088c8c86870bdc1a140e39116038a002c85300090f6e26f846284eb222c13a41bd881606f2170c43708ad0a3e96c825708620b841ed840d051d0fb62a882430ae615d435081d503a60fb42c4833917462f8cb07821b01be0af46028bf502e605dc1cb8331071a2f3a2c4c2430ae615d42a881d503a616241f6cc2117560fb45e145a7883a107c67445519826090c2a8858d8aea30422a8c4ad204e306a1f6c68d01be0af42a8822502e602b41f64589895a3ea22c0c8831bf115e64418e0a88ff567c080429f88fe11f414f45319a26352a268c58b02390eae18180fa87170b545ec4349849e0e2a163c8831b21090e1a481d304863ab45dd8bb1083a22241d58bc50cee2f0c2998baf1a26569c26889db105227a407382c70a6114ce2c880b305fa03fa268cbbb111219dc5e18591083a0b54689838d2b4e276c9f489e9058e0c0c3aa8bb9095613421d5d6091785090e1a4960f04860eac5f28bdf0ca6503406f895f057a086c299808f07aa05cc0bb8bdd17ce0554291c39706124e921d5c24306920754b07940d01be0af410d808f02e605dc0aa80f501ee0b4c2c8836718622ffc9ce82a48487583c1a481d5174a2e6c06f940d057a2eb40b98177110e2eac2c8857906622e641c6824f05aa0e5416b81ed0606090a02fc05f03910a2e1fc828a871b0ff41d5434986923ab46098be1176e066421485890a4630742c0838d183516062c080e71052300a1c6c589176e19e460a838d17e60d443d98bcc86a3569c1a8852a8b13220c60e8523ac12306a1a4d40d183a19dc5f0960f1806108c06f88830a46086c0478bf3182a394c0a189db0ee60d2460d452398262f84b078c03281a307444182bd02ee05cc06f86770846194c3448ba1183616441988bcd1a26026c3b789db13c627a44b5886f0a461e341a6c4f30ad90cc602a834c811f19b4346808f015a089210dc68d0662086c05680a30102017c0e3421b8d1a0cc409c821b00be0204233438b880a065c184838a8b0f036c5884139882604e40d84581884651447128bcd17e6093c689840727a1119e95183e108ce08922bec5ab1002010a2bcd1c5261e1e7c2b54179a7c605e20c1c403030515a68e2956d238a5302148d1c11a7a0a422b0c74f00850cf61e08248851f0cf4147400b8d12002a2a8c4ad21a1134690484d123f11526b1388610a8f100c63f45418d8a53a229fc0472729041e0d181068a7748a4149453583f63bfc96640cba862032a299c88317dd14c65dc8617177914beacb935c8a4b18cc23d95050c090a5614a8705051d147e3248fe1001d14668e288370e564f7c30544f99106380a275c8831b6d138626e84d121f5137e44488831c2912be34595fe893303242578498899b16943028073285112c62be8292894f1d54253449989f6160c2b34495852a0a4c0268044891707ec17b929a88f718cca9444718efe1ddc021446f906220e41aa446d884210ac275446b981e0e5c600420b84160a4a234c7cb0525119e31a80928893158430743ad82da0eb2223cdfb1ca636b2219c6510ca634721fac7f71a390fbe279809501250f464418d10879b15d49a543c98f4a26da1d6c163005d0e864418d36871f058c091818c871b19dc72981430707276c30b89e9058e0ce21b3c883187d0d5e3fb811106120e5c970435193b61dcc1a4c9e9058f162404e4145900e21a416540218042005c0a242b3856626b2085c10b058d07c6126909a83df07bc0f8829e86871d541e392fc86531b249d1431b8b7213c2115c42104550c1620a93c285f733d43fb8d2685bf24e416f429f853e0b7a05cc12d01720212084c10926590bbe3aa884683c3214c99b4007800e0782173c00711490b7e00386c28587001c4d342b3800e269214fc00711550a5e00388a0851b1fc4753413d881a04f213fc65b0fee4d8a13bc7fd1002032212ad26f291a48fa119c9dd27124dcc3128276845710746cf41f99112383a0eec42b071d076e4418e44823f222c08f41c39106222470841bd886a223cae741b3a5a20a3c033831b046506be4479576830310bc1d484a08217042c0388180830f) (q (ReplayFast.packedGroup 6 0x394c97089db13c21d541d8830d13d2247c90b95df06761e443c786eb0566138a03ccc1901de112c228803f06f202cc20a81b10222393c3189451185e30ec614865f00f204a660587b315022ff2077c0ef187a3064442803f06f2514461780b3082a06c45e08c3b05fa30a41c481290c5a228c232412998322214614865f007e0de45e09451185e02cc20a81b10222393c61d82fd0f660e242348bfd0c5a228c9ea87f71ca611e44ed89e1231647fc4f4897b10622b442e6847b0bd630d2077c03f023e30ea03cc88b208900fe60c83fd1852197c61d8bd70ede00fc03c845105aa21845f589db0a6e0e6c24f80dd13d219cc61e814508dd01e63b78c1907fa197c03c8beb05e214dc1cd849f0ce630f4210888510c2276c4f189e9120e11bc43780ef0f1a2ea42a6809b03e101e63b78c1907fa197ca068c3d110a21844f189071b5602542c880df075500fe60c8c3b007e221461e8ec317d630a461d8bd71782306420f803f110211444428c3d089e0de43b783fd06061d5403c8bfd1c4a0ef461791f10976092c3c4957b0f2e47ac28985f880f3093c70c8c0b03321dbc18488f30ab2276c04a8d170fee30bc33692c7036d00fe60c8bc118522f5c3b783fd0cbe30ec43089db11be27a4491821f02520b4c22582d517d604e4605803f187a2a8c03c8c34807f302c5e087a527661f9461a8f05100e360c1ba80c3041e00fa09cc65f10c2276c4f488df086e087475e8c3d09ca2b443c6880725320b2406183e71c3e0f3a094c21f18522f5c3b7865f18320ff443089e712962f0420f819906f230ec2298235187a13943c6812917d60bc409c8c0b072e144c5fe862d095638942f99200827304e460c423598522f5c3b7865f18320ff443089e712962f0420f8453072a087c61d8e1906061d5411a83c91e0a05fc8c6423597d6092c12781ed05ad087e6148bd70ede197c60c83fd10c2276c4f48bc1083e06641bc8c3b0c0230f409c8c0b154630d411a844b05aa2fac10f85ff13c2247c4ed830911e6099454183330fe21fdc088940b185d08d63b7865f18320ff44308c0b09ca1e344f3894b083e06642298129072e2fac5fe821f0bf904e65e0876f0cbe0ff443089db13d22b4440384e50f1a04e416982d517d60ec411a413997821dbc32f83fd10c2276c4f48ad1100e13943c689e71296107c0cc8453072a04a45f582f1046904a63b7865f07fa21844f3894b08a6278c48389db049e36ac16b88f3012a0c8c2c88bfd082604e40d881b702521fbc06d85248c03222c61d45ff97fa17f66dd85e48bf311e431642cb85962ff202fc68d00bd0b2e18482fd0b220af406f93ab02960cc48da81731869087e17880d9193e087c3e082ca8be711e461745ef973e20445d345ed8e961dec3ef45618f2e15843ef45e7a91a4adc3ef45e588263a340948155036d175e17489308b8f0e5c5cf45c581be03ea294d24124da134c88e42c5aa6e021c162452581aa00ba280c95b177513b6a068bc289d330fc257c885183511be2578aa308de302a257cc35250e2fa2237d28717bd065620188a71b0e093c6a8410191123802028c41310a21104349805128763fc49e68ed909d206540ac81010122471c2378ecc894350ec29e93cd02e2055409c808088e719549c441f3911607ca22ec40f08b90f8e20793288747220c660436186a20ce4255847923250d463a983031d1100f67aa83d5262e16443d1868f0ad64a449e480750e9600f43ee41f390460e9c6f940f981be164415e87ef0ad63b647468073020103be06e82f101f101de29e81f301a201dc294805707ae02b40aa80ef2b1908b620a80b305fa04e40d88129010203d2028c4150166014208fc591023d0146a1d93cd09d201440d8417585c6214421f8f3f04ae10441b0958f01a6079402a8d4902e9088617c84a0840b04a404081bf85ea03d20dcc0b305ea0e8c0fd92cd0b8a096408082212b39011633680b3082a0bf4022414585d208740a291ac83030bfc0c0413f81be04ae2c894c281f310e40e2853d02e2055407a404595d206e409580f900ae0114acf40f981b603e2073cd1318b5008601580e7182600840e985371775041e210841f1a49039e073826d0041039e01580210a6e039a066c88108e60f6a015c021039600aa019c2f1020d00ae010822d037e2edc0158887178a0f245e1402b827e08b40df802117862f1433b8bb7084200cc5d78d1313b627a4437878d0142201c7568ddd01c216441cf802b23061fbc84a403397863ab401980b3082a081472781b1019a18c429241bf845a06fc5e1424382225702116c22d03a6306c010822d04da0a22116c1d30042090c44084af11020d44116888318390d4644185d6848700841e483e303a619e401084ed183a2f34216852b13b627a4aef878d06a215d4121850c86a300241a844ed87c6008444b807887c7008408e8ead1b76393a14ac889183908a644484d083c3220c4448d5a83671dbc66a413fac0e0082083c7a709d901e617886890f4e1644ade87dd0fb614043a58788806710dc0cf841504ae02cc171807907c606cc0d88033009a0364083813e80c30bc421b819f082a095c05992d1052a0784032806104510b3606980d9005d06ce21b819f082a095c05982e303660b322c3c3b105d2087495e43d191120f42268c88319310e7e07091d084b7) (ReplayFast.packedGroup 6 0x21cc1ea83d70cde02d40d38f1307ee35c46998da1063e0a9461d824f0332394c3fb865b297a276c4f089e51c8223cc4bd867d0b460c8c4b185cd04f213cc23b839889c73c4c11f831e866f161423b935c864b083cacd431f9a6638f40e78c3b139e32f2123c3031b920c0c1ed888105a60bd417482472876471c48c8fd502961e344038edf1ae236846f4824f132a24a44888f66848f0c0c1ed88811c320bd41818d7105d236841278d330332169c1fb8025048e113c0e78309187632f447989cf068e246c71e81110fee0cda0d2c66f0715023e0d2808e84f35744192827880f701ec145427990ba09e2012c2ff0606009200cc4e109c5005e00c801703090246048831e83c7222c0f18075262d138627484e10a5113a626584d709b243fa262d11d1d7e131488544e3a43e446a25dd59f005d12be17a83030d8d072617c8762838f0bf4195410fac020c54040410381ca18cc31881c9038e0f7c06b80810206043a173c93b05cd12ae47183ce892b167407e447b85e21e9c28d446f860640aa234c0d32c250c6618c81272b1907166b2824a82e3165c21c853d038a05c407d44658b2603f2229c0e106750fb60ee89ec879701cca4c43c9876651fa0b8c17101610ed62c280ff275602c20bcc0df0d221614a3581790f150eae2488542846b19fc7214035806a08d21c5c689016a067c27d8585017617521afd41306f102362c8808c8597034410f818883cf0ebc0f342bb83da2d1a153c303264100960128e3484670ff41cb82332acd080604a81f0804b384c012886507b600fc15382bb1a66197c7b98555059639046f4908d04022a8a15dc2a7004a219444d83db007e34cc6d083310cbe0ff421086c7211a35c48539389071a093c4ed941311e627a46f4835f154646940b48e40854f0094432889b07b600fc153838b059a0aea1c5c6c7211a0ba41e38202859b105418280b30362096409182cc854f009443283db007e368415381bf05750a9e84682a71ae10e2617a80f503720dd606d802e869b0eb40c8433b8b1603f219ac95f057a0f840af816501ca0154acf433388424ab2198c2f506570af406f815f02ca015407a4025804a384a0ffc75103fe092a175c0ed01e61fba16ecd8502620a36172818c81d30f2c4794025807e03a40128e470ed20a3415d82f5082a02cc0d880f50246036c24a4025804a391a165c1cd01ba057c0b2805504b10b261cb8334837f105418280b3036206e4091802f01b606fa0a4ccbd039e34ca012c2f5281a34cc0a483c7055212ec3c086d705760f1c44082f51c9e51444eb8305258638f44028025128611e47134149a81a34cc32f81491bd20aeca28841513ae02cc71e85231b91052621d882302920aea159c43b2605052672780b30c62274443f40e99c8e00fc363908d02920ba41e380e90553114415940e9807e1b1c8468149078e0ba432f938901d2080e154921081d3276c491803f0292080c6f4849f1a66581c8e180e91c82201c6e481531329080e75e8149851a36840dd803f211a35c415388811c32091c8468d71054e22040cc824f05aa107432f83f90d8e052440f82030577073c65e42038576372495d9439025e18cc04a82031f2e01d402187f117110aee18488f30ab2276c04a88631b0a1fdc71e42a78332093c16a841d0cbe0fe41c6938905ae073c4ed89e3197a23cc48383231b560a9c6e442b3889e47c2154c44b245503a61e382e9087e03843d791c301d20964b098831055103a61e382e901c21ebc12c80e903d2064a153c09528710a5ea1c82e505b90a36a068d3284d30efc95a42658b164eaa12cc2e901e908d614b82ba843f0494099802e83e3162c07b41b984b2567a067c42d07d900fe06795d7007d06de44a82ea819f033cac4803e8353203c285958082af0af406f82d10fde503c86840ef8ede03bc689414586060e2209cc35d1a2504a616b832b006103be75a89e2819f30ac01f80cf01de527c5d58661293e2eac0cb8687281a0af406f858f282604a461f814b0f0e30342748c37186219ec4088aa30b4627b44f7893d115e13cc9c985f68253163c06f82bd02ee05cc02a80f681df527c0778bc2819f00fc0948687250e30ac60d8bd917da1dbca0684e90aa2278c4838dab012a033c82c4129985600fc0948c1b17b22f0c0778bed0cd255643348bc30ede0ff432f8d1313b60664341858f02ae03843c393ff187e30c461b867f09ca168c3c6834d12c904a60948139085612bc60d8bd9178603bc2a883fd0ede093c16b838d0332276c4f188f30646241c5ff88911b5504e65e18c3f2b6203ba094c38b183503be60d81cf175501e60fd83b51fb2268c0d4955e807f00fcae58c3a807f30a460c8c3b007e01e407784510896503461e941318160bf432f813913da27749c48fbd0ed21fc446982ca81df01e461d803f1852197c60c80ef1816503461e888502522ff409c89ed13ba4e241468fbc82732a8c61a8591057a037c0b98177066104a6442841b07fa0e5c1848453047e251461789e9154630d429b868d17d60a9c403859101be09a4266833081df504c03ccc3b007e30a432f8c1906f210540599451036230bc08880ef08a2112c0948079187a3064077844b08a200fc1bc80b3082a06c40889451185e2f0461d82fd07fa30a432f8a2f00c22fac1c481b90c5a228c5fe84790fee))))) (q (q (q (ReplayFast.packedGroup 6 0x123e0e8825f1925122e3aa955d0fb90f9602c87d6858319bc1a980b50a5d002e34482c107e2002a1e9c005040e0f4c685427783aa3142103c38b000a1a5402883bf040e122c13b83e489171a241df859728d2460c242c0d5043e064a233c597016e0bf421cc14d01f10f963aa82a708ca21e44254275999e185c66540418b56222c410827500821e5c2be80430e9621121e9c1d504be31421dec8891a1d0e2e002838b1c1e074c697438b800a0f4c1c581d300420aac1de43d3800a0e2c0e9838b04be0ef60ea8c548717343c1c5802105560d3a1c5cd0f04be0d3e0e88c9686031a242c295e682fb343c16a8cd4818300140be829719b2074c06042cb93d216f214bc17d000a0a5caf582cb03a2580c63a42cb852e57ac6744297877e0a5c16581d303a2364463589d729fe0aac1468d3b1b0e362c2748d7a85970a5c1df8cdd19d6075462189d729fe0aac1468cc319c233942748cda852f0b2c0e981d118d60a5c6c782eb9116096c01e42cb99ba07544448c43133650e44eb94ff25760aac6718cc319c2339430886752b4e15cc2ba8ce919be1e8c1758ee6851b04bc146943884b747141534207877e20a40b787551fea2d1a0bec17d17b9071e1c58eea82fb05f42268bec82fb00145f081d31761014612f8378800b0144002895b027e363a0b3c17d154503066ba95eb1af10016a06895b000901266a38d131b85001606080050091030606095eb000a014427580c1038e256c060800500a236dc6a0800500a205a46d694491b62257c21c8da504b62a8a060c95b000a01445f9404980a236d2002d40d00a200144ad813f1c2a04fc087960d077e059c08181a10d2a09a406f869112be0af4103816907be0f541f2815f06020b2c2b9897300920304281856d0da216c478d4301827e137a165d5271c1e0c044f9896d05950c065518dd485971a8c3088e08845b26744cf89e913ba2a8c2988dce8437184430a8df0800b0144002895b183a220c5d0825f1826086c60b8c1d045a0b2c5e6422d845a306a165c52b13b6504c4f4811a800b0144002888305950016028800500420b2c4ad8c13182e102460d865712be504c1f08c03154627b44ee8d1310c22f343b4848a82372a8c60140058cae014416586770856256c06f86910b0a046c204878b0f1a127443789ed13de2774457885f0fe2306c0028c15057a052c0fa8c17077a1d54301884a8597256c60e40058b2e06843488005023502ae3088c30801f15c4007857f01561212160c5830ae2001428f42058f1a02a208dc0df0581024620b809080a30814028813f03aa31fc075c0df0d22257c15e83d502be05940aa811b08ce03aa102d40d00a20754102802118022e745fb8bfb17fe037ca09859117e20f4c0ce8bc904b7096c4f6420583aa01440f58b9c81f302dc3be85450601014607c820505960144081816704d250340ea8c7118d231bc63b8811110e2a8c4f788af069e15da028c2cb03aa123c0288b9a891f2e6c5f28be917de221c5f6822d178e14ac4ed89e928262a8c5ef42cb821e0082102c16904be03e40ea8b9a800b1e7c27d800501920164247903a82cf58141d281670a7a0b2a07cd40d01f10146250805084030a945518cb881f303e410081d501f2142c5d5959101663f9c102450b85fa0232103c41112be0cd41ef8756840310444af833507be04cc1038aae81f322240ea80f902060ff42858c6705aa093c0878269197632d433a861102d232b4689876f2b4e278c2ba890701be328c100827a8a1703e408181d50a36043c1348c6118be40c415e850b18b1146e07c851b0206075420e80df12be512481882bd07be0f540a585230a8612a429245438a8627b44f789dd115e344c2bb88111905150e14e819d0f1a0a9464185911a2615ac4ed849d130207d2292cca502723212291c12b1971146e0b480f888cb165ca614169a892037c34882bd02be059429140f983aa05a45ed8bad05aa093c10d825f185a0e3416b839503da504c4af8c3f01f209dcaaf416983aa05a45cc821b1c4a2f545e99413057a142c5e5416982d21194712802103aa504c15e814b0a361e3407c8c37185604e4152451b8042093c16a83f9083a0a744f689ef13e227d44ee88af1222252c68982b126ea301c613851b1849119601081d5174a344c4ed89e90142504c2f74169849e0b541fc867703aa10740f580df0d221614a359413057a1e2c3c68b9f053a0da401489f1128a24449ba82b1175608441b2830308ca47247f24103a57650e405680a30205043e087813302d2062a291c5850f1602c4a3581f1281d146e1b285768a17052c279c811154626142bb44e98a564b6c0ce4441903a46aa048c1a110a211048e38919279a0244a1d433d8cfe054c40893c084830f0419e82410ea24ee2271c66307fe026c13c8d1313b6279447988b12b9111c61848423270a152a1ccc597016a03ea019c59100650c8e2ce84f0863f064c69f884e84f31dbc04d90651a25009617f8024848f50cc0028470804b0c0c0128e12847f13ec335933527ba4d720f3c16125bd009601283031b9103de2c2959f06ea03da012c2f504f2072c13c82470606009416981e7072e504c6f441e783d635c41fb8da1197a10749ba824f032e08fc4a288f3187638f418481e71bd109e61238303004a0b4c17a82e909c60e5c0a483470222) (ReplayFast.packedGroup 6 0x102c020846305fe0f7c20c8cd518aa34dc68183a11546348c4f689dd07461fc41aa812507690ee620383ab1a46278c3b791e51d210c6e33b84272a290a560e5800480830c840e98041052a0c6c01d843f1d3a306a18dd60300820efc18d83a791160c7e5a38755063d0c6e0e981d1052a325a155cc4d03b2569a14ac1bd00810636104946a8083074c19083b9031a097c71280410076307460a802128a6305c4ed83131302300c1d382948083063471283b904be074c18d8023055601046a98dfb1ba213a47024041831a0ee418d82ab004610b4a1c8095257618d431883bf025e097c20981d303320c841f2847500820c4c6e7848f2b7a0a5a020c3212b7a010223ace0f062637521f2cd4b0626355218dd439012a0efc0978e2504be104c0e986790332356c7018e0b00460aac6898dd71c22276c4f2842502a618442d188df130225b424783e5038207d42fa83cd04a21c7c798418d8772074c0e881bb0d2a0de464c83bf04d232440c68c97063611d409295d90162036c232447583761a541bc81d303a209a4648832100560c4c6408597077e06240cd95b8889b1a541bc8191033605120c6c1d303a20ee40dd869506f209a464883bf19321134178831b0b2e0364092831519260c4c64081610319036607e80d9016203fa18dc1bb0d2a0de40e981d10cf2313407389db13ca27a44b68ad1079a201c19c859d0ea63dbc18d8192889b074c0e88c9707730c8420583b908ea11341dc8e2508160664190812f2bd653fc04280951a36008c14b802b085211fc11c83131ad6123c716447f812a35cc12783e51c71113620583210772113423ad5db00751136af581d104d232cc1908d1b0056102c2d681d1080b0a940e8831319810f9e0d185a903f50c4e0a984f2857f57ac66a425d85d20eec189821d057e40643f6802f01a609742eb43ab8b7e348a170cd2b0c2234ba14ac31305c20a5456643a3a3962914620438b9112305a1b0c889176d029e0538bc506ba2ed21a2cbbf0c2a2ee2171cbbd0c222efa162c8890af10a560a5854e84af301c6898bca814f2eec6898bae8127097406984ff014e024a008c4fb00210886444858083db220c14a411b8cae194c5d24087aa6e0b1404383450911042e261925c8183046c60e40ab87ce042a033c0dd087a068417182570822155c05b8edd00cd00ee01580c1000a00ec226803b03da07445d58e25015600ec0de83671c4a07b4214819907720d841c58c310cea1954351840b0b460f3419c83a305f20884059826507c211fc0d843a38aa22f644ed89e1049e101c3b7896512f606a4311811100b90e2e0de8367133a267c4f489dd07162a8c2a885cb18190e2e0de8c3e86c34b5461541ed889a2f0a01dc5e30d2a3ab40288e250716074c609855f182a0e8c01d888111060d8460e403b8cea3ab434a80510caa0e2c0e98c130bc638942af8c150b460e8c0cc8413075630743d98bcd049e101c68995a70ede276c4f089e3035227a44b2897b120e09ec13e8aa30c4600ec0f68111074e53ca1d5cead1c4a074c60a85e30d2a157c0288c1311160d860f9817f1806054c1b043a383a6306a1c5c69500a219547568e25082619d45db8bbb177a222430885a317860e2c17e8baf01de344cad380950a2e27840d8897b1a290e2e34a80510caa2edc5dd8bc307161ecc5d7438b87fa222416a80ef2b4e3f3c0d4433f8d921b1441742098cd613ec06d80d501620eac01741fb90a21a3c2b741db8eb2092a0e4c8891835063e5df81d1174d00ae020844d0056010406080051a5e07440c781c913ae32e20e4c2f908162e9c96a80b303620cfc1dc820903f614ea0c7cd2f03a210a40cc840b186e0edc0c78d6d197253fc09794391c620254247418f9102578c21a81da805701040608005031e0e2c282802b076e102c0e4850500560edc1e9840503a211d41d184290cf231946608d1313b627944f4896d256a32cc1e685bd0671123e12783e4880b141401583b7081610140e4c1c905f25594ace8519183d1016282802b076e0f4c205847518aa33541d0841908c50e860cb83a10ca6093c04d84050b7e279445884d507cb344c203876f00b90e2e28295eb0055063e020818f071657ac0e8838319560edc1e9c12f2872028c05683ad03110e2e0c78041089a008496a8288831f0104002818f070657ac6914383862a0a0617f83b4840f022c0c8418f808200140c3d5cb178501060608005030e01040c7820703a62efc0ea8c5113ae50e46688095111203ba103c0050182061c020818f03a6347a0c7cd0b1bfa305c0cc8429077e07446498413025e275ca1c8d55012a093c203876f00ba345c3f88d611cd607b418394f480bb276c4f188f3120e0c1c796827c8083061c1c580c1000a01044448041040e0e0c01082ab0ab6093c16a82bb05ad0106010804100ba0f4415581d109a101760108041040e0a041e9818f00ba0e0e02d802080bb10a49f681d10ab6324464c80e7070601721e9c2ab00410a0601082ab189209e402d8cc884f3102412782bb04f1063e1df8803050204dc3a9859d031e3dbc30184ee840f00841558c4c80bb3134ad381d9096a12b40369265040e44b402e84a527064c6a103c591095a13bc8a68f9b0e9a3b6a0c3c3d3040e074c247417b9116165c27d817b0f461a3c98b881f01b6159c40c818707c9)) (q (ReplayFast.packedGroup 6 0x373467242dd9b9a33ac0ce8cda844f33c468f8d2519fa0c241cb91b50296062a083c3b305b902860ec81d3025601b4005804104f209dc4ed89e91bde025405680a3020e34746968d2701de02840ce8ce3100e089c67f410783b216440e9806d1a6204ac0208107056b0a5c19c4107879a0e9c0838d250f1a0a7213cc99f13ba09de689837b07ea33c20ecc1d3001601b409581d902624e2c05680a30756276c4f4809503a6348c69b8d2f01de02840ce8ce9100e089c68141d983a604ac34a889b0d8e01b469182e10ede4a020e2c3c7038a13c2095c029001503de3fb8e5326fa173a014c87307b20d1c091862b016a03da005c3730256038400582b5005201b434a85b703a2313413c8cdc801704ac0708373056a065c014806d00821a542db831503a233741b8866b0016082413b831907ce07641d083ed076d0dc60368029056a0744020831506e6160c1f28e5313ca22c41b880952b7108262c28208874710b42148d90856b0ad41d18462856b00a464c802918b604ac0708c6b049e118c2c8806d189201040618429054e0e9c107878d056a4a9caef44638052325a20cc0411a8d0c660b0831880530754014439180da0e42014c1d3083200a41d1c7a308d900a620c806d188204ac06183a30742118c62182d5049e00a43c6846d8b2201041d3446381c204aa0bdd60902f50e9e18183a72b71078e3d187ef29e2222c0f1874b2c3a1f5a21bc13b03550a5e3a983231aca2d1a0bec17d19d104ae21b806d02560d3c14b4437825601b41b6441980da31521d3cb470eaa16ea1b9c06d06e50e460208cf886e70dcc0e8829686e70db464b4371989210041f2436d83a60a5a18ac31519da074463c427784ee07440e98c92844f0ecc113843703ce00ba18ac1d303aa3112100c309072e46d20cac1310cda4fec2ed87ff2915039e09a84910bbd01b6a06806d0396039c0b49031032a08041d383151a9657ac6a64315800a256c0cb846d06e235ea100c1d500d906560ea8ded2bd6375a036c1cb01ce05a40368373206231a462c8c83054a57ac640859106da03ba073c06d289205a407381cb000a0dcc0ca8201062a35b4af581d51aa90c562138197000a075418a84e3049e256c6c543159bfa57ac7184201832e35bc71982011b3d06566308ca718e2256c1b58c9281cf256c0e5800507222a8c4f689dd062a0c2421380e71a2604fc6ac40e7800a01b41b9816913ba039c0cb895b0329039e20c80e71a261136af58c648833323caf58caa8797093c0cb84e28723072c002831502d201b41b9839112b6065c6ad8e03040236421b8c24f09c50c561ad865502d201b41b9844507fa072c0028309072e0f2c4088aa313da27bc4fa81d513ba249c4a5886106e2083c18a876f054e319218ac31518b90f2e1cb81d518ce32b41c68c76874f256c6e7439192b632621b6c09512e509661e282ff1e1609020b2c1cd01ba05940af80b104b10dae1cb838c81d70444018406d81d601b2094c12907190d261b682ae80db50340364201849e108c271406d84020d240ea806d12b65124702406d86920754100836b12b6065c0208daf0396504c6c48dd100da25721b5c95b1c150d261008cb5289232bc1a4895b19210d260208c7b18be0ffc0e5941318de321415bc2d5072e0cca100c169299a08040ea895b00820adc1b581cb12be5124a0984191bfa35546c583491ba50dae0028f731b610ade0cb86750c22168c15b8295022e504c15e814b09e6373c6a5928d11aa236446b896512f6267c31186a2856f01047018d5b286e36da100c95b2826072c0b494cd0402037ca24852284030a5433a861101be257c15e841902960dac1008945133a1a8c2798c590ae6530c1ff82a5192e0adc63a42018bc627a44c0829d03ea1e3424e852d04010dae3088675195a319c6458c9918ee0e5c1458945129226044b681f50d460f3424e857319463ea4660431587fe31b46478c83056f0b541cb9374806f184401b42ab86120e42036cd5303ba3742020c65500da049402086950556008418a82b7175e2efc5dd83790cea3894171832100760bc4ad385730aea0ce407087a704ca1fbc2f2428583aa0a140508bac862b01b40208bc3056f01b419081cb00750aae190806d0076049434a81cb00a10a160ea85ef175908b630a8c1680db0c8414a806c81b3356c1168d5480db580c142806d077e0e9a036c041024a0a5c06c83a500da0c7a06cc041024a0c8406c802b0cea0c541d082ab067207641db881113da27bc4f982b7115e25b435183bf04d20f942d185770be2052c25b916b0b910aae02081250642036401586950b6e0aac1d282850b3a4ad41f28fa9089a064424e8c4d0296344c4c381f4862b184413483e485570a142ce832101b200ac2f183bf1f52064c1e5819081b303647618285824a010414b41d999f6075462340d984ba0104092826907ca0efc1d186950b6e0a5c17882850672185c0ec8277062a0aac2cb80d8850b0bc42ce836b05090e861d08d1087cb313c0ea8d0883b30e8c1db89f312da1a8c0ec829701c211921dbca7b03aa3d0a1d1c67727da0e860ea8c56850b0bc42ce8193050a03f214bcc5503aa343a13bc2771a150a16069821e84af26744cf89e913ba2a8c12b412586420494142803a824b0c8414a9603081616b4af581bd0642346c0158297076e) (q (ReplayFast.packedGroup 6 0x34dc7228dcb1b4606641e483ff1ca6093c21493d10549045608683c9014626ec31986310ad2014e17f8240803b041c023800b081e0f14aed848325aa01b4020801d1b8a38fc6958e2d1b36101c21681991a26093c4f3894106120652023c13102aa0454083800b00da01040e88cb3078a185c3088e53193a276c029819311be06440a58161028e011c6c98cbb079e030c0f8415580da0b84083411580da010408a414191620d8cadc4107801605040aa810700820f140c0927705fe090497682590a3208541254141820e04c6005804107920f1493b82ff04824ebc9768163028e011c02680f50496038428c4121878a0642083c00b2bd6002c090848302fa19e40a08121020e194c00581551a26569c4ed89e9026238ec71f819d032b060411c41319a26276c0cc83ff0262168c7228d9d085a093c47983090302379a0bec1410242041c005806d0906069c32984451a62055468989db1a6e34bc54a8d2b19d227a42d181d7085621b414e829911ca2024406878f08fa0b0a0a0c1210016120c020806d19f2048400581411b89055620792e2828301046e38dcb062606046d441218082041c03681150242074465981d10cf2066432995a70262168c65c41319a26276ca7282988243315408cd4371a55045608a8cf8820f002caf5800b020e4b5408c8e3100164b54716800b0906002c0c0800b25aa08e41898e388233002c08392d500da348a083c00b2bd6002c08381190242121c0e88cb3078a19e472989db13d210bc6558cc1085a21b4403812b83ce0a02090c00b090e07441528cc119660c4c65c4119820e010408ac1d118fd041e036804119f231546978d2b01b3045c01b4053878a064ca208191001b04140c2400b801a01b40298cc90cf201046a0812b1aa2002c06c818b1aa6394c4f2896d079a0ce40a0800d00a6356206cc053001a01046ac829700a600346ac8d5500da332433c812b1aa2194c0208d4100160ce42ba861508921a8c6a9899d0262041c0da938b1302352c06c83d5032a054c44585a10c7657f42fa40638aea0462029c05300c60504036805300820ce41e393af168e1d549768d651a7e5494043406380a6002c031800d00da010408a829702420ce42ba95a70c2a582c70241218cea19e468541198c2a569a08ac0631a2627944b689e312d61dbc029806d0082076415a405380160454006806300da01046878db503320ffc68989db07923754212830911e6093c9d792ed1b1e05b40f48052822b002cb05800d1c1e00347048675001a018c329806d008218442d18d0f033236d414c8d132b4e53944ed406380820034095806d1a0e002c03181150792373a08ac18b033210946d6830907fe111c4ed88f3049e361c9d7805325da05b40f44063801a04ac00580411b5a37f40318dcf020e0ecc6fd80370222064a031c00d0256002c020806d1a0e582c6fe81531b5a0c24212865507fe19e40cc8b171bf6111c01b85a313b6279408c811512c6237c4c088f3038207d4128825300c60b9a006c1d3001902860a593ae801b003409080a1028204ac0368ccd0ca60104662800b067215d41378ccf04ea1fdc729844908f227843139378824300340368cd10142010414b80a10cea0034036800b008233140958ccd0ca60ce42ba861508921a8c667899d133e041c4f489dd198e0dec2398397033a1fc42e1888b078e401a050c00d00ff01b466a400d83a64ebc020806d001604ac03f80a104ee058c0b681551b0a003468989db1246083a006c07f02da002c0b1815502de0484020806d0256028413b83f90fee09e41c692ed028a014c088817d001a336a13cc04100da002c095807f014209dc0b6816302aa05bc0908397028a340a090c04100da002c095807f014209dc19c812102da4eba090c07f001609e405680a303d2048213cc07f001602840368d8504f2344c4ed8923041e0aec1c6805319c50aee1ca8190841f052c0b78cff08360c241cb836f1a56083c153427980160284329812b00da010423c86170576361413c42bb879a189c14cc3771a2509de689876f13c627944b5896d04ee0f1c1c7819102da05540a28cf884ef0ce40ec8cf304df04c42d28195271507662ba865308f20f34314851c814304ac005804100da01fc0e980a1031704c4737938b0096028c090c3ad0315028667886551a3a0f1ca3f819306ae33f2006c00d044d01fe005960b03a604ac03680a10016010403f8d1f28b20bec0ec869d0aea34bc19c888b0ea64a04942812106450766020806d025601fc2198cf504ee278c4b582fb28b2347c69381d90c52189c34b851d006211dc23c81110672162c7788193108249c20ecc04100da04ac03f800b014209dc4f2896d05f6516468f8d27079a0ce40ec888b0b3a1d4c93e927909e20486a4b812083b301b4697407f81420764095806d07f2010414c888b05761a74308861519e60ce413b876f0b3a1d4c4f189e7064607dc4b5894b08ee359467f852100fe09bc11342bb80da0104a2e857505690a66050806d05c204ac36381d90cea01b421980412b4e34ac2df8cf90fee1dbc2d189db13c225ec83a8298844f106c79e41d9825601b41fc804119e2347413b87f713c2247c691888b05760b2470c8cfc8143002c095806d0082074c0ec80a102624e2c04a81b507b20f54083822701de344c4ed89e905ba) (ReplayFast.packedGroup 6 0x804152403b814e000c5e1800301ae029c4ad940d000600840ae94510cda01dc07c867501be0af44af8ed907aa4a5402b826501fa15cc01d415d80064eda08ecbcd03aa2e62067cc1703aa2e9a053c0cf014e000c4ad8021177e2eec08e8baf00c60ce42ce82ce814f033c00180210d2a029c3d2849f06f22eec5df9451175e018c19c81478b3a3b9a053c0cf0006008434a814706f22eec5df9451175e029c03185870671051e0e580ce828b2e740ea8bf2819f033c81180cf028e000c0109451281a2edc5dd8baf177e2ec40778063012a051419c4147800650347564113973607545f040cf828e044c0018021019e103c4ad8bbf02ba029a067c1470226000c06b895b172e2eec5d78bb1178a033c1e541478226000c06b81470d3a02345db8bbb175e2ec45e280cf05aa093c077838d05ae3f3c13341478226000c06b8591011a2edc5dd8baf17622f1406782d5049e03bc1c682d71f92099a07cc02117d2305c5ea80f904563024127876f05aa08ca01dc03b185a308c0318bda807700ec12b86a30c2a2f8c5e78c11180a101c15b405b828e016a089c11328a2572c0a3c0031d5a04f606f833a822751440018113023604f44ad8338827b15d4280411b823607542c68c1282372e942ba8ba28227000ca28811b0042016c09e889708be063c1a28bc51a62059c5da40d7805600145d9405b8006046c0108ead00b6075460881152c1a08b4351899d13d2504c060405b80063ab408d8021175a2e9c5d18ba10cee1854351899d13d2504c1424003800600bc17c8147005e000c17c805b008f0f1419d80471e3d016e02d81d1000600bc17c840d035e57ac96b83390b82000c01782f9081a57ac96b811301ae016c001840d25ae0f1432b8193022206744cf934b1a55044e001802f081a0be41e292d7001606bc0c8811302da34c401795eb00060be420692d701ae002c1e2805b0cae06440c98113022205b40ce899f0d461854697419d93ba235c204962703561da404a950a832b15a4153402f80b60744017415b83fe076c97781fd093501d634780b70b0a19aca19807f12b21ddc104807528d61eb40ad824707d2468a017c00305ea00ba0bec585016e10e2017c003065605f468780030d2a016c0d3802e82fb075402d415faaf62d1a06bcd230aea3462013c02701ad01c619a80af12e5016e001807105fa547c02d409d8efa50cc04e40d78776087c22b40c98efa50cc233407d85fa01f49e6943b01ae03443bd815f01ca0154105405b80e2000c34a802f8b22002c17e805b054e0d0c1e381ff2756139ca6183a703ca00bc0898565019217ec2ae8671103a1f9c18e41358b220384a6140b985b6112c10b4071800604d417c840d0172000c09a82f9078a06540388ca1008e0cea038c003026a10341e295db18ea0be496b8c55035e330433c82f308b20f7c0be854702aa32ac00582a518fe0c240cc95770aea11246598113275e036c038816d049232e441b8811272e0cf430a821122c506560018135081a0f14aed82f925ae31540d7867905e611641ef817d001631fc07f8f1f01ea15cc65080db0892044c659417d803a12a42028cb2817302cc0d880b902c703d4091c12302c3002c1ba41558b0a139a0a3c0b70b0a03fa09ac13500060c1405984150362048c1c48002826b325c1b68331000503de32d80f680c719d403141318b0a0b0208ac021182d00f6445803c821b196c54040458b160112083c3f7044d03e60108c26813b165c07c408785d2114a03fc66b07cd01b620f83a280a7103caed404981b60c02021c679046900ee32a803e80570c8401d401d864200aa005c0a50371000e0368003001600740e882be803b000c005801d1b2a1132001c00b0006010404e4003801657ac02481d1003a002c1e0804105fe09049d7807102264bb4093806d00fe0f541eb80490cf23654650808704961d443a480032346010c029930f079232e403182811955021e6b28083046247240434049801657ac02440d3ab72022ca61409d85fe1d6408640538f5611a2024c053001610d4024801c80a70e44005801d1b2a01b462a8d37032e014c674824f0856138c69192ed024e0a02029c06d1a6e0074005804108620bb497183c51686014c089821d0126034cb098d0307561e3418d40838462085203fd2e324ee0bfc1e085ad04824ebc9768071026a049c0c2930f0a321b141064049878a223c041401d801657ac00e8d6b0092007403f81070832002c24183c50cf24b546b48d731ca610b44ed89e513d225b41e68d630326162c088809d006e35b2086c58b0389041e00e807f03a2319203fc049003a01fa024d5eb0015007600595eb0039011e1038192803b002c023840f25aa01b40208483078a576c00e8191029601246e28e3f1a5638b46cd8407085a0664689824f13b623cc46f8309079e051c11c4049808e002c1e2801d032604b4091810703224b5420795db0906069c03680410c2204c40868049022a0ffc216819902963674729824f13b623cc46f8309079e379c0a3c0c305ca07c2024c42d0cee01046e380490596276a086c04100da002c02381a70906103c1e295db020e18440988677032604b4091811125aa1b1c32a8cf905c2348c67483ab07fe04341e4876f049e10ac4ed80a3054a27a44dd8309150221b4319863111e60d942b48fa68263)))) (q (q (ReplayFast.packedGroup 6 0xf401d888b0a4e2efa01ec01b03a600740018bc2806f06945df401b803a008401b803d10421a2c0cf88510b4a098430284fd09fe133400d80570e5e5254a7e403d803a00840bd803710421a2c00e802100060c8401e866f016a067c1a9807d1a9e53f49ee9494807b00dc00e80210cde21440e34037a81a007401080b5006e1a3c2c2807502f600f201bc01d0042000c14d8347022200740318037182d01f66a7810903f5008e5f08023180501de00e92d50041008e1279148803b174c00e8695004607e406683bd014e007401181f903921a541ed88810a4e0f841e393af25da0e3c0b6812d03d212ea00ec01d110200ca02dc0e1090100e62f3923e803b02a40f68889015602a400e8039110202ac2538e4f0c6618c40ca401d910202ac2538077015202ac00e80398452512403e401d815213e40f082c70046007404288810156129c01c818b07a20b142148199049e02a444183ff1bae0c243b7805a8157008c0e180a9ac1202a4011838a80ef220403b40a9823e22041e3831e80b723cc4ed827e8047174c02d802301521a541ed81d1281a0ef2054c889192d029e0e9834e81470164051405b8ba6016a051c5610fb50246a6185fb074d021644484ea80ff1e9c23d80e12b05016e02d8023045204fc03ec1d107a1016e02d807d004606ec756407d80b62204481836080b705ec02d40778b2e0c0c23283c70915016e44092ff00b6077c4408591262e078c43c82a680b7047c444805b0376008c440855b00ee008c02d81d1192206ec626876f0d421a7c19c84790b22095202dc88125fe047c440802300b64bb40888f6b0046195403e8269030601fc4448c491a0e337467d8cc9032e026c1848423049e236c0d5407d8046220403e807f077e222432a8c491a0e3424664809b0812132430885a303561fc446c904112f64efc682407f911233b203ec8891892341c68494371991016e002807d0642024201ec23f00fe0632011c03d00460d9c011803d0392220421a845c807b008c440803d24ee137a01ec0290906580cb0588890046016c70486110b1602140598415060a00f40f8408582021b1c6ac876f0d4249ba02dc889004636d46fb805b037e356202dc1011c12168c10d865308f2019a01ec1230361008e011803d2b9607b2011c8890052008c2ce875309e2582c0af4023abd600f427c805b044215d4042943925763894081802313ae0efc24980a3015a0b141e8844303c211e42c8863711061dbc6eb924302a60a0c8c882d102b10216b0585332bd600f427c8221058a11e42d184eb0c2a19540f080678fee154a01ec17b111222041a8806707865034609805b17c20d842f18881182215d47b587a30b2200f440f817f180635dc259815301b6466c8a982ad230901de813875303ee096a033c05b1ed60baa02dc88125fe22041f1803309bd00460018011000a010401d8bfe8083008403380408023503401081eb004202a4348858501be1e2c397895b0076178c00181cb057a016c0bc956b01b207540088c1480b7504c15e814b00b500ee0108003007601dc96a8655010a021c2ec8125016e0a3a043c02b01ae07445ce40858076256c03bc02100061a5403b80511766074c5f940778042165c001800505e203741cc80fb028a02dc020403bab9600840bd802100760c0c05a859701fd018e5de81d3182901860f5802080770c8401085970bc6000c75681a1080600ec21e82f101ba0e6c0e680fb02e218fc0a580ab016e105c1f9824d00b6065c0ea8c1d1806030418484272789016e5d08bad04022e7a01dc00308063ab4089803b023a504c02d819703aa307460183ed0181016e5d08bad056e2e7a01dc0031d5a00842cb82fd016e1712010c05b0536016c00180210076572c61b403b80b601dc1368063000600ac5ff8063000630ac03b80630006018461f803b0332000c2168403010a021c6068bd905561542043cbc702722f7a042c18100b5018603b806300b600ec00185cb28a202cc042811100c200dc619407780c600ec001828880c7572c02d4061981a0c4c618405b8076000c0e98c1b000600ec0e98c13022a06ec34a837900c201dc17887a500b62f3403181470a19016e001817500b62fca03bc0030076074c08a81bb0d2a0de4030819900562f845f9842900b62f341ff824f28a6276c47983091f96300a030c03b0006074c60d8077000600ec0e98c13183a04540dd869506f201845e6945300c6276c28689e90b0e0302030c003022a00ec030945118060c4c60a4077800600ec0e98c1d03761a541bc800300562fcc5f0803b085a304c3298115142e19e40cc840300b62f34a29824f0ede276c4f184e511be27a447989070f221e3c568830d061601dc0e085e902a217acad38965035213dc0f7827c80ef093c06280c7054607bc16b405b800602cc20a9451036230540888036807700ec17f803b05d2016c00184ed0006035c02d80871786069c0018076810f057402dc303007700ec001895b030d00ee001803b0d2a016c1bc80a71786000c01080e108f61e9c2c8856b010e35da053c003177600845df8bb7177a0b8c5d880d70b46029c5d7824f05aa04a2053c0b3082a03ac0d8405b8396016ca0681a70006035c0468077857a504c0a5807680b75034001805b027a046a01dc03b014e000c0e58bc280ef008461b8c1b187e) (q (ReplayFast.packedGroup 6 0x2e0a069c0031afd033e0018c86819b000c61740cb800632da064c0031c8103060018c52817b000c68040b980063062056c00317f902ae0018c0a8153000c61e40a7800630ea050c003175102460018d70811f000c631408980063252043c003197d02160018ca880fb000c63e4077800632c203ac0030af501c60018c7280cf000c71a4065800632f202ac0031bd101460018e268083000caea8dc880731dec995401d85ee10441dd92fd0682128c3a3831700c90046001803d192a38340288e1300aa00442c8807c8023000c6d98d0d0cfa00941d985910192004444085ed0082000c6ff81971b66381c08b85a3003a032c3a98df508f2184c01c4011800603246ff8591076619f40088e0700830c640c8816b00810046331819700210156001803d192a01446868d8d00aa22040018e130b222d1c03395b880ab10a400181971b66355c12784e31c2616440128071010a381a028c03d000a000c012808c8077054c46f8923007500f6001803d00ea0524001803d00ea01dc0018055007a01d49d48087196e314c001888b023e386497f931718c6321c6398807072e0142043c00300aa222c03a803d004a021c08f868f0f4616440bd8ee70fba1f6c0f1874b0f1201bc4e94087800600f40448087286e047c2db4089807a05ec044407d81220a9a03ad40d00a9019e3c9846e80ab000c033803d00aa01d403bcc7d039e33da03ac003007a019c02a8149000600f4033805500fa000c2c8803d00ce015403a8025011e32a40be83c7168e0a9c3aa8d65038a01da047c003110a164401e806700aa01d40428087839e34a2042ce530282279202ac00307fa00940b4832b039640c47178e371b82359c6cb80551bc101f665f81cf1a6901de6bb80b9067101d60018067007a0094038c00325da049c1da80631c69019e001803d00ce01c4012800303960cac06f80f5011a02541ed8d7101de3682038c003039e018c6994067800600f465e80638b22015e97680d3275d00f6ad18031806200f402b819707f256246e581cf1a6e40c4943837f070a37b46d18e3906120b54127809b0ede156202bc031007a562402b8dc7110a073c6979031250e0dfc6f38d9d06d638c202bc1cf0d06163c2ca95750f0e2204ac4805700c64a1c08c8d2280c72214ac4806319d2366481881391b01018e4428421032e098cac482d5049e0ee4271807080af562467c903106fe36a409c8dc2807b562402b803d1971015eac48cc0807b00f41ac864f2aea22042c786830f0e0fe4ac4805718fd01860618539275d015e0cc85950cf6298c6558cb30ede344c2d184e513b627944b1878d11be27a427a84f727f22b44061880d10120f3c0a8814f0bd20a7c033403dab12018462a403180ae00c4ac48d6d007a073c69740318b2a56240188063007a35ca031d58900c656a401e805fa062562402f8d4c80e340c4ac4805f1bc5018e01e8d468063015cac48031039e34da018c0572b52018cac481cf19aa00c402f8d02806356240e783b30d06163c3c38d2b022e168c018861305ea056c19c4063ab12073c67c405780ae018401e8c6080c340c4ac48cc118fe0a94442805f8142080202bc0572b1232e202bc0572b12315202bc5952b1232acac48c7f0b1e1ab4440865f07ee56246608c650d060d643c38cb30fee394c01789db054a27a41d995df0f1a4f2417a815b27ea4aa42594055910a0ada028c15308e1010617e80408023045c2d18e5313b627944b288b100221002020c05501fd00f62c7807080330064270803d0a52133c923403d89b6550201dcd8324a20dba01bc0031c8d00be1ae885e8057000c6e44023800634ca010c0031b41004632d87f70a1e1444008401d8cb61fdc00e862f12ca25ec4ed85cd0a2a09fa00ec65b0fee14242838011865a09fa007c0031c7900167098003803a003c0ea81d300060084002842100462e5c008894513d2081414e4011801e0754011800303a62e5c0088ba70a6e2e6c0178b9d2c1e171c00e8021088a0a2c08e803d1755008e00e802103d60074010887307ba0d1c0088003001e074c01b4005802200740108003001e074c0ea8005175a2f1461c825f068e023cb078c01022230cc607846b0219004600e8003001e074c01d80111785003e011895b000600ac0d3800f00820074010803b00b6063a020c0030bba00aa011c00f000600ac0d3801d0d2a0de40088537019d003e007895b001e000c01581a72b961782007c0030056069c043801d004210240cb869506f2068400880cf2c1e010401e8bcd0046276c007403d8b2e02dc3be82fd117203ec05e80d100bd003e729800e8057000c015803d2b962eaa01ec02b00062e82015c02b04da0074010887307b20f540158dcd008100ae03b801d00c2000c0158bf3003a000c010804100760d1c088866f016a067c01e869d001e0074010833701ed00f6001801d0042067c01e800f00060074010887307ba0d1c00293ed0d2a16cc0a181a50abd01060018c1a807b000c00e803b1835000e00e8002805f007400180410055003e60b800f1829006e00781a307e208240d64005805e001414d801d0d2a000c0288020800b006c01e849f000900f600e8003003600f40e98bb2807b0074001801b05362fca017c2950037503400d829b003a1a5401783788037503400e802110e60f5400d81d30006) (ReplayFast.packedGroup 6 0x1fdc8f940298026001401b8065002a01541cb8021001600a404880f90d8e0b548f84037800a0c8400381a7007a0d2c03c4013835e001e02395ed008e004c064801500aa00dc2138aa313da235c4ee80070042346c02992d9004a151c03280910612065c33196272396229c07c816504d6008c0d5832f0725001e02e801500aa00dc00980c9154627c448889ed13ba235c023867b084e035c12784070272007c96a8065032e198cb1391cb114e07743b6876b0fe20c1c188830f004a102c1aa8111026e06ac007809704e602642d1800705720ac43c882de808f00dc00980c9002a015400283db07fa011c010800b01220adc09c8025003e53fc0b48078808f0f6c01b8013019200140238065039e072c01140478cf6005402a88111c5227b44ee82cd0122014409c802504be007a009c01500aa00dc213801300423dcc01181990cfe011c002889b07b60ff402483d3059a0094001809106120e5c8fa805113b627844f488f3123e38a4541880722cd01466898e53003e273c00740499ee601e2023c037002600847b980230cfe005402a84271a360bfc02995db25b201b41ec804713b6237c4f4886f0f1a0184952404780ca198c01285492396394c07c87f1001e024c073834c8027004c061803700920144af6800b0122101c12796010046066400a8055008e1e34246801f01f2344c4f189db120e452413d802501360f4c032404780160244203824f0332005402a95df06d227b44ed80468093002c048803705a60b5403680050546005402a8d4500460664aef89ed13ba002c048804783ba344c0128383003d004e00a8055006e109c00982d300da01243c680b10016008c048819905aa00140908047029600942e883ce80db2204abb83da8093004c01b800b01220b540028d450046577c09089f3029612aa009c04900a2351401195ed006e19fc009805d80160242024c04900a30014058801500aa00dc21383db00160244127807907a600a401280f90465012693380370162008c0cc878d002a01542138881001602441278047004a07744f688e1121e2b441a483ce808f02c4011819907a6102c032805d009216142429508802b029c1d8801528260a342c48078802b00941d894130016000c20180230122005403280e508c206bc1e48119008e1d8c44080370042014421683cb003e16140368837244a0292036c42f02550056a098023033202441d8802908b6005407c86c7000a01b4689802d083e276c44d890d08763af43478823056600843c682d5049e03a2072c005007a583c03c40a5814a03d4072810b221904661d4843105da11641ec8454822f0914125837d10f10006390800081bf1de424c805881630af40bb8173289200fc05380b10606037cae241158eb20912085c0f50982448a07ac0a501ca135c25f910e81cb136c26c810a81a33ce409840a5898a3afc26e84c724b10206319952280db3dac1ed406780da070202ec409003e197c07c80912c4e093c04d89e504860172017c01f287204bc4eb809501f202441278d13080e0172016c2a90405007e01f801580ce00b401295f3022e0a1c00f80151c724f34068821f2b690056033802d004a57cc08a81171c02221400a8cab0cc60a1c9438d991bc60fec0878e31005e0ccc3f882d305aa0eec1098d69032203940528534802b019c01680252be6045408b8287003e378c6558e0107f6113c134810f275e4bb47168e31020a0444099821f0b46020400a94191c720f8433d80f5154500b608d8d232892019c718811b1a4652dc6f1811907ee1114190803d250e527c01695b11b3235a444082b71c71046e08c844500ce06ecaea82868233019caeb8e00822f575c033411580ce52dc143840b2bc9044eaf9825f007d04262c7944902ae0d6207ac9ed11ae27cc0cb865d12c60fbc0d540afa91a12c2047c6870701017e0478cd500be0244a5b8bd880bf0244aba8d4d011e33546b680911102223444c8d731ab219ec55183fd13da235c4ee805f0086065cb13866317b200f41bf82691ad235ac2d182b90a2210da02fc881012222346b988991ab22f64af9805f0049023e0478043015e073c6ac40afabae0242047d5d50121010e047958918c9009e088810c803b06cc691401198ca1dbc655400b8086002c17a8109003a00f400881350009007617a81090656010c03c8591003a03f49d5802702c101e60118065009b073c002400b878e06441e3800b075a013400181330325013600583c702da0eb4057816f02aa03fc07a859101c2064c02682930a824c3c16c404380860be420683c708b20f8400593af25da14fc1d6404392b657ac01195eb05e6015417c840d078e116421a8043008e57ac084895b02aa00dc08980c905f211844408ad113de22bc4f6840d08b20f84148815306723d7c4ee95eb05f2118444085af022a1024201807900f904562d789dd08c2220442f800f0fe2177c088819d00c9044e40880c882130c14059841502c606c2020c089110a021a015c8190ffa0bba000c3650fc608bc40b8001227d00965ff8025008231fa012c0251b6a00ac67c81a7289200f2015c04118fe073c6da8025abae00aa001c003004900fe001803e8207000c78241018006504207dc003275103e6001908c81ef000c6f540eb80062f0206ec00317ad036e0018ce681b3000c5f540d78006))) (q (ReplayFast.packedGroup 6 0x226c3aa85910cde02d49ae825f1aca002c00d805b006d006e6b28001002f09148e2801680171644000800b022a510c8e28092800f00840148378800b00040178005016e053404e8002800b00a405c802d000600bc2c2850500520084002810302fe1d54003919d234201d44ba89b529aa01348654005806200a40028007910a02a2002c0290042006c07580dd01b203340e782d5273a001400380ac806300a4055402f805200fa016c033000500a60318002804b0004012401f8052107c20e841b003e1a94add80bc80530404a0980f6804f01b402a802d21f1009602580fe803f036ca0980d2803b000401e80b315d200d424b401591161d54009c0010b2209c2008c58f0145003e00080fe801b003491f90fb00c248c2006c00d0026014c92b400da216014488d400ba13a000604885950002002c0488113007e0ebc95a8097012256d4954821f075e4ad41e4830300fe12bc008801e801702440008219007e0004005809107925754018400b875e0244005955b012e0242005c091075e002c006858f0039002e04883af07924aa4aad92b900460c0c257800b003d0036048866506b20242000c03f078e000401f8015001e0644011807300190056000803f0122003c0c88023020a0614035801513190006000803e803f228c00f4001802a000200fc01f222244940289100803f007c9248061246d007e009805324bd000617a830301221b1c01186810bc60ba4a0093c70d5a02042b480971146007411d8837107a007c04f8001223e49bc00992428003009401390df21aa0004897402780f201b49244025a1ea01e490c401f8606004600782f50022002a00ec02311460062008c01d039e0042007c0912b120094007809105ea007c33080a525da0f1c97584090222017c04d81ab11ba279c00a8f350d5900962ca8090801f024417a80250086003c17a802500860264048866927fe017a012c0910b2a072c181940d005231d41278cc105fe325c00f82d3004e583c152876f110a00bc012810f1755009e01380910d0e00540ab86a68053024404c9350804f02442cc8091011e166c0e582ff0eb21ab41bf93511102007c63a8c97071a0e540138baa802b163c048400b85fe0bd46ac876f003d0026abf80fe800f0d4c01d804710a602ea002c0050086002c0038091011a0de2002c00900fa0014067802904ba002403e8005019e00a40488071002a02142c293ab0072035407e4039843e00e40cd80fe80730e940c4402b80ce0c941574015800e0054020808901de000c04a8dee8053001c002835f019d00560018005019e00240f9807c801300140678007002a0de41e48008802b0014a0980ce80130c84003808900720282002c0210182000c0038015000a010404380a100120efc01480850b2e015a014c2631a26276c4f48ad1100e0a9c5a3808325d900260038089002a0014020802101f6000c20d807d06120e5c0148077001201ec0384029800e02241cb8015000a0104050813b0219005601080070112005401c8378802b00840038379000600541df80e3005601dc0148003002a222c01080c10196054c33e8091000e02240578065014e260c4ee804908a2113c8f7404991160244003808907f2344c43080850ed2165c02487450fbd02be28984950ac6409a053c5a300ca3e342fa40158042030406581530cfa0244001835b000e0104043801510222a8c05089ef13e609a445788e300ee360c2d180c30bea1254032408d811a000a052c0030b2a00fa051c5910005026604886690d0e03cc0788224812f1d640134093846e005a048c303000501fea0780d507d5004e269801280f3133c009406d89b2004a032c61300250186263801280bb130c0094055897e004a029c4bd0025014625c8012809f12dc009404d89b6004a024c88b014500ae445802a808f1a2406f403daafe02ba01dc39d01a100e6222803c806f164403f403585ee00e2017c41b046500b62658012800b08f400240298cb6198c03b40278b3606440c982a1002e13c4abd804f0b72126c4258603067e0e1c7ee4023832600fa00cc01909e2004a010c13f0005005e27780a50025005603e8089010e033c10080ca8027004c61083390212000c009c13f0671003e2cf81b6800f572c0014005ac12000e05383c7001e000c17480208007005402a8013000a106c00782f50122101c00182d3000e035c127940d0046066400b8065025e104c12f9439005e03e4363809501da113c8b7855922b243d418780c7018a00d200bc04d0027003c00181bd000d003e009800f00f25034003400f801e580c012400f802600141fe801500aa106c0038309072e00dc03280171102009c048805113b627844f3891f1296041c1458021087e127c011819911e60934541803b0fe21fdc0648f47001d005e009803700ca001400a8055072e001c00b91f5004e024416a80210052127c01140298026001400a8055072e00dc0328017004e024480791f50052001a013c01500aa02cca2884150362009c0074029802a01541cb830907fa106c16a80510042276c21f85b511e60324126803a802f004c0028451002a01540038013000a00dc032940d004600a42da80c902a60b3404883970642462400b8047005a215c07c91f3016a56bc8384047802600dc0328005002a01541cb83210d8e0ca44e7800f274e) (q (ReplayFast.packedGroup 3 0x3f2010c00d00ba01e491940038102000a00fd5ab000500761ac800280371e1c00140158d02000a009c6830005002e3568002800f199c00140058b2a000e0018005073e00141d880070446000498f40078016001c031877d007d002e0058445002a0ff403180a9110a00141d8801f000e1da4010800101d600fc06c80dd0cfe01a402c824f05aa1104066865b10c2276c1bc88df121a0e64061802a800b002c22280048017572c00540058eaa001444580128017018c05c40078b2211bc031889700420de41a9803e800b001444d80070036002c3aa85910031002e05980bf003a0114abd800a803700a401f8007000a) (ReplayFast.packedGroup 2 0x1801125de004401280050006004c00d849b0dfa561cabd800101fa038408b8327002d000e00980030022000400d801f0011000e00880010032002c001800d01fa003c014801d002a001c41b88430c12022c011401980220062006c00d004e003401090fd009e4432014c00100de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38886 : (runProg 6 (evenMask 217) (s38886,get4 s38886 0) p38886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h56 h62 h68 h72 h80 h84 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38886 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z2987 124),Z6512,(R u1 Z3 1)⟩,⟨(R u84 Z923 84),(R Z4054 u12 12),Z7651,(R u84 Z923 84)⟩,⟨(R u29 Z1506 29),(R Z4990 u12 12),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2234,(R Z5721 u56 56),Z2234,Z2234⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3264,(R Z6645 u108 108),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1128,Z4214,(R Z7826 u108 108),Z1128⟩,⟨Z1733,Z5127,Z1733,Z1733⟩,⟨(R u109 Z2409 109),(R Z6006 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3517,(R Z6843 u68 68),(R u1 Z408 1)⟩,⟨(R u84 Z1245 84),Z4479,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5253,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2553 113),Z6192,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z562,Z3716,Z7312,Z562⟩,⟨Z1400,Z4692,Z1400,Z1400⟩,⟨(R u103 Z2058 103),(R Z5528 u56 56),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2781 u126 126),Z6392,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u124 Z3031 124),(R Z6544 u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z970 84),(R Z4083 u12 12),Z7704,(R u84 Z970 84)⟩,⟨(R u29 Z1557 29),(R (R Z5017 u12 12) u56 56),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2297 45),(R Z5770 u56 56),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3319,Z6681,(R Z270 u8 8)⟩,⟨Z1155,Z4314,Z1155,Z1155⟩,⟨Z1774,(R Z5153 u56 56),Z1774,Z1774⟩,⟨(R u16 Z2455 16),Z6038,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z485 u12 12),Z3570,(R Z6862 u68 68),(R Z485 u12 12)⟩,⟨Z1307,Z4531,Z1307,Z1307⟩,⟨Z1947,Z5280,Z1947,Z1947⟩,⟨(R u49 Z2590 49),Z6224,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3762,Z7387,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,(R Z4910 u12 12),Z1440,Z1440⟩,⟨Z2083,(R Z5577 u56 56),Z2083,Z2083⟩,⟨Z2820,(R Z6424 u108 108),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3093 124),(R Z6574 u108 108),(R u1 Z43 1)⟩,⟨(R u84 (R Z1036 u68 68) 84),Z4122,Z7742,(R u84 (R Z1036 u68 68) 84)⟩,⟨(R u93 Z1595 93),Z5058,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2321 109),(R Z5853 u56 56),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z298,Z3373,(R Z6763 u68 68),Z298⟩,⟨Z1191,(R Z4354 u56 56),Z1191,Z1191⟩,⟨Z1824,(R Z5189 u56 56),Z1824,Z1824⟩,⟨(R u49 Z2499 49),Z6080,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z507,Z3596,Z6958,Z507⟩,⟨Z1342,Z4568,Z1342,Z1342⟩,⟨Z1971,Z5432,Z1971,Z1971⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6268 u108 108),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z750,Z3823,(R Z7539 u108 108),Z750⟩,⟨(R u84 Z1456 84),(R Z4932 u12 12),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2152,Z5620,Z2152,Z2152⟩,⟨Z2874,Z6454,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u62 (R Z3182 u61 61) 62),Z6610,(R u1 Z100 1)⟩,⟨Z1091,Z4172,(R Z7779 u108 108),Z1091⟩,⟨(R Z1657 u80 80),Z5096,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u45 Z2338 45),(R Z5976 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3462,(R Z6817 u68 68),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1229,Z4427,Z1229,Z1229⟩,⟨Z1847,Z5226,Z1847,Z1847⟩,⟨(R u113 Z2521 113),Z6140,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z541,Z3651,Z7151,Z541⟩,⟨Z1365,Z4619,Z1365,Z1365⟩,⟨(R u103 Z2021 103),Z5468,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2708 113),Z6360,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3876,Z7611,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),(R Z4968 u12 12),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2188 u108 108),Z5675,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2893,Z6482,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3011,Z6520,(R u1 Z8 1)⟩,⟨Z927,(R Z4066 u12 12),Z7661,Z927⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z4996 u12 12),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2238 u108 108),(R Z5734 u56 56),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u1 Z206 1),(R u62 Z3280 62),Z6654,(R u1 Z206 1)⟩,⟨Z1135,Z4226,Z7844,Z1135⟩,⟨Z1737,(R Z5134 u56 56),Z1737,Z1737⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6014 u68 68),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3533,(R Z6847 u68 68),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),(R Z4498 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1927,Z5261,Z1927,Z1927⟩,⟨(R u113 Z2557 113),Z6200,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3724,Z7332,(R (R Z612 u68 68) u80 80)⟩,⟨Z1407,(R Z4696 u56 56),Z1407,Z1407⟩,⟨(R u103 Z2062 103),Z5535,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2785 u126 126),Z6400,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3035 124),Z6552,(R u65 Z29 65)⟩,⟨Z980,(R Z4096 u12 12),Z7725,Z980⟩,⟨(R u29 Z1567 29),(R Z5024 u12 12),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2303 45),Z5782,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z281,Z3324,Z6688,Z281⟩,⟨Z1165,Z4323,Z1165,Z1165⟩,⟨Z1789,Z5160,Z1789,Z1789⟩,⟨(R (R Z2484 u80 80) u108 108),Z6052,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z491,Z3577,(R (R Z6866 u68 68) u108 108),Z491⟩,⟨Z1316,Z4536,Z1316,Z1316⟩,⟨Z1951,Z5293,Z1951,Z1951⟩,⟨(R u113 Z2604 113),Z6238,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z682 16),Z3769,Z7500,(R u16 Z682 16)⟩,⟨(R u84 Z1444 84),(R Z4916 u12 12),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2116 109),(R Z5594 u56 56),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2827 103),Z6430,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 (R Z3101 u108 108) 124),Z6582,(R u65 Z67 65)⟩,⟨(R u84 (R Z1040 u68 68) 84),Z4134,(R Z7749 u108 108),(R u84 (R Z1040 u68 68) 84)⟩,⟨(R u16 Z1618 16),Z5062,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u109 Z2325 109),Z5906,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3405,(R (R Z6772 u68 68) u108 108),(R Z321 u8 8)⟩,⟨Z1196,Z4374,Z1196,Z1196⟩,⟨Z1828,Z5211,Z1828,Z1828⟩,⟨(R u113 Z2508 113),Z6090,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z511,Z3618,(R Z6994 u108 108),Z511⟩,⟨Z1349,(R Z4573 u56 56),Z1349,Z1349⟩,⟨Z1975,Z5442,Z1975,Z1975⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6276,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z773 u80 80),Z3843,Z7543,(R Z773 u80 80)⟩,⟨(R u29 Z1471 29),(R Z4953 u12 12),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2158,(R Z5643 u56 56),Z2158,Z2158⟩,⟨Z2878,Z6461,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3232 u61 61),Z6620,(R u1 Z104 1)⟩,⟨Z1102,(R Z4176 u56 56),Z7793,Z1102⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5103,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2359 109),(R Z5984 u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3488,(R Z6823 u68 68),(R u103 Z345 103)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z4432,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5231 u56 56),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u49 Z2525 49),Z6148,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z545,Z3671,Z7166,Z545⟩,⟨Z1375,Z4656,Z1375,Z1375⟩,⟨(R u103 Z2025 103),(R Z5477 u56 56),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2734,Z6368,Z2734,Z2734⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3880,Z7631,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1494 93),(R Z4973 u12 12),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2199,(R Z5698 u56 56),Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z6488,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3018,Z6530,(R u1 Z14 1)⟩,⟨Z953,(R Z4074 u12 12),Z7681,Z953⟩,⟨(R u93 Z1531 93),(R Z5002 u12 12),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2243,Z5742,Z2243,Z2243⟩⟩,⟨⟨(R u65 Z232 65),Z3298,Z6662,(R u65 Z232 65)⟩,⟨Z1143,Z4235,Z1143,Z1143⟩,⟨Z1756,Z5141,Z1756,Z1756⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6022 u68 68),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z459,Z3540,(R Z6851 u68 68),Z459⟩,⟨(R u29 Z1267 29),Z4514,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1934,Z5267,Z1934,Z1934⟩,⟨(R u49 Z2576 49),(R Z6208 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z3733,Z7354,(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1411,(R Z4718 u56 56),Z1411,Z1411⟩,⟨(R u103 (R u72 Z2066 72) 103),Z5541,(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨Z2805,Z6408,Z2805,Z2805⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3079 124),Z6562,Z35⟩,⟨(R u84 Z1019 84),(R Z4102 u12 12),Z7733,(R u84 Z1019 84)⟩,⟨(R u93 Z1581 93),(R (R Z5038 u12 12) u56 56),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2313 109),(R Z5803 u56 56),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3337,Z6705,(R u72 Z286 72)⟩,⟨Z1170,Z4330,Z1170,Z1170⟩,⟨(R u103 Z1809 103),Z5173,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2490 49),Z6062,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z498,Z3585,(R Z6876 u68 68),Z498⟩,⟨Z1327,Z4550,Z1327,Z1327⟩,⟨Z1962,Z5302,Z1962,Z1962⟩,⟨(R u113 Z2614 113),Z6246,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z718 u80 80),Z3795,Z7521,(R Z718 u80 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z4923 u12 12),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2133,Z5602,Z2133,Z2133⟩,⟨Z2835,Z6440,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 (R u93 Z3147 93) 109),Z6592,(R u65 Z71 65)⟩,⟨(R u29 Z1050 29),Z4146,Z7760,(R u29 Z1050 29)⟩,⟨(R u16 Z1626 16),Z5067,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u45 Z2330 45),(R Z5956 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u72 Z328 72),Z3427,(R Z6798 u68 68),(R u72 Z328 72)⟩,⟨Z1200,Z4388,Z1200,Z1200⟩,⟨Z1832,Z5216,Z1832,Z1832⟩,⟨(R u113 Z2512 113),Z6100,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z530,Z3633,Z7035,Z530⟩,⟨Z1354,Z4588,Z1354,Z1354⟩,⟨(R u103 Z2009 103),Z5455,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6290,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u16 Z781 16),Z3855,Z7559,(R u16 Z781 16)⟩,⟨(R u29 Z1478 29),(R Z4957 u12 12),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2171,Z5656,Z2171,Z2171⟩,⟨Z2883,(R Z6466 u108 108),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3237 u61 61),(R Z6630 u108 108),(R u65 Z128 65)⟩,⟨Z1108,Z4196,(R Z7800 u108 108),Z1108⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5109,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2381 u126 126),(R Z5992 u68 68),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u72 Z389 72),Z3495,(R (R Z6832 u68 68) u108 108),(R u72 Z389 72)⟩,⟨(R u72 Z1237 72),Z4451,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5238,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2529 49),Z6156,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z550,Z3689,Z7247,Z550⟩,⟨Z1382,Z4671,Z1382,Z1382⟩,⟨(R u103 Z2029 103),(R Z5499 u56 56),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2757 u56 56),(R Z6376 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z901,Z3884,Z7638,Z901⟩,⟨(R u93 Z1498 93),(R Z4979 u12 12),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2210,Z5710,Z2210,Z2210⟩,⟨Z2946,Z6494,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3026 124),Z6538,(R u65 Z21 65)⟩,⟨(R Z959 u20 20),(R Z4078 u12 12),Z7692,(R Z959 u20 20)⟩,⟨Z1553,(R Z5007 u12 12),Z1553,Z1553⟩,⟨(R (R Z2265 u12 12) u60 60),Z5756,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩⟩,⟨⟨Z264,(R u124 Z3309 124),Z6672,Z264⟩,⟨Z1147,(R Z4239 u56 56),Z1147,Z1147⟩,⟨Z1762,Z5147,Z1762,Z1762⟩,⟨(R u16 Z2444 16),(R Z6028 u68 68),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z479,Z3550,(R Z6855 u68 68),Z479⟩,⟨(R u93 Z1292 93),Z4518,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1940,(R Z5273 u56 56),Z1940,Z1940⟩,⟨(R u49 Z2586 49),Z6216,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3739,Z7369,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z4906 u12 12),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2073,(R Z5555 u56 56),Z2073,Z2073⟩,⟨(R u103 Z2816 103),Z6416,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3085 124),Z6568,(R u1 Z39 1)⟩,⟨(R u84 Z1026 84),(R (R Z4107 u12 12) u56 56),Z7738,(R u84 Z1026 84)⟩,⟨(R u93 Z1591 93),(R Z5046 u12 12),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2317 109),(R Z5813 u56 56),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z290,Z3353,(R (R Z6724 u68 68) u108 108),Z290⟩,⟨Z1181,Z4336,Z1181,Z1181⟩,⟨Z1820,(R Z5179 u56 56),Z1820,Z1820⟩,⟨(R u49 Z2494 49),Z6070,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z502,Z3591,Z6900,Z502⟩,⟨Z1332,Z4556,Z1332,Z1332⟩,⟨Z1966,Z5418,Z1966,Z1966⟩,⟨Z2628,Z6258,Z2628,Z2628⟩⟩,⟨⟨Z722,Z3811,Z7530,Z722⟩,⟨(R u124 Z1452 124),(R Z4927 u12 12),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2145,Z5611,Z2145,Z2145⟩,⟨Z2870,Z6446,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u62 Z3176 62),(R Z6602 u108 108),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z4152,Z7770,(R u93 Z1076 93)⟩,⟨(R Z1653 u80 80),Z5090,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2334 45),(R Z5964 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u72 Z332 72),Z3454,(R Z6808 u68 68),(R u72 Z332 72)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z4408 u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1836,Z5222,Z1836,Z1836⟩,⟨(R u113 Z2516 113),Z6122,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z535 u12 12),Z3642,Z7123,(R Z535 u12 12)⟩,⟨Z1359,Z4604,Z1359,Z1359⟩,⟨(R u103 Z2015 103),(R Z5460 u56 56),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6353,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z3868,(R Z7590 u108 108),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u93 Z1486 93),(R (R Z4962 u12 12) u56 56),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2183 u108 108),Z5665,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2889,Z6474,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3259,(R Z6636 u108 108),(R (R Z163 u8 8) u12 12)⟩,⟨Z1117,Z4206,Z7811,Z1117⟩,⟨Z1723,Z5116,Z1723,Z1723⟩,⟨(R u45 Z2386 45),(R Z6000 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z3501,(R Z6839 u68 68),(R u72 (R Z402 u68 68) 72)⟩,⟨(R u72 Z1241 72),Z4468,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z1894 u39 39),(R Z5243 u56 56),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2549 113),Z6180,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z557,Z3708,Z7271,Z557⟩,⟨Z1386,(R Z4678 u56 56),Z1386,Z1386⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z5517 u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z2772,Z6384,Z2772,Z2772⟩⟩,⟨⟨(R Z907 u20 20),Z3902,Z7644,(R Z907 u20 20)⟩,⟨(R u29 Z1502 29),(R Z4984 u12 12),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2229,Z5716,Z2229,Z2229⟩,⟨(R Z2970 u60 60),Z6502,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z2988 124),Z6514,(R u1 Z4 1)⟩,⟨(R u84 Z924 84),(R Z4055 u12 12),(R Z7653 u108 108),(R u84 Z924 84)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z4991 u12 12),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2235,Z5724,Z2235,Z2235⟩⟩,⟨⟨Z194,(R u62 Z3267 62),(R Z6648 u108 108),Z194⟩,⟨Z1131,Z4216,(R Z7829 u108 108),Z1131⟩,⟨Z1734,Z5129,Z1734,Z1734⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6008 u68 68),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z429,Z3527,(R Z6844 u68 68),Z429⟩,⟨(R u84 (R u72 Z1246 72) 84),Z4487,(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5254 u56 56),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2554 113),Z6193,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z563,Z3718,Z7323,Z563⟩,⟨Z1402,(R Z4693 u56 56),Z1402,Z1402⟩,⟨(R u103 Z2059 103),Z5531,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2782 u126 126),Z6396,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u124 Z3032 124),Z6546,(R u65 Z26 65)⟩,⟨(R u84 Z971 84),(R Z4087 u12 12),Z7711,(R u84 Z971 84)⟩,⟨(R u29 Z1564 29),(R Z5020 u12 12),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2299 45),Z5773,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u72 Z275 72),Z3320,Z6682,(R u72 Z275 72)⟩,⟨Z1158,Z4316,Z1158,Z1158⟩,⟨(R Z1786 u39 39),Z5156,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2456,Z6046,Z2456,Z2456⟩⟩,⟨⟨Z486,Z3572,(R (R Z6863 u68 68) u108 108),Z486⟩,⟨Z1309,Z4532,Z1309,Z1309⟩,⟨Z1948,(R Z5281 u56 56),Z1948,Z1948⟩,⟨(R u49 Z2591 49),Z6228,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3763,Z7390,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1441 84),(R Z4911 u12 12),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2084 45),(R Z5583 u56 56),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2821 103),Z6426,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3096 124),(R Z6576 u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z1037 84),Z4123,Z7743,(R u84 Z1037 84)⟩,⟨Z1604,Z5059,Z1604,Z1604⟩,⟨(R u109 Z2322 109),Z5856,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z300,Z3375,(R Z6766 u68 68),Z300⟩,⟨Z1192,(R Z4355 u56 56),Z1192,Z1192⟩,⟨Z1825,Z5208,Z1825,Z1825⟩,⟨(R u49 Z2505 49),Z6082,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z508,Z3613,Z6970,Z508⟩,⟨Z1344,Z4570,Z1344,Z1344⟩,⟨Z1972,Z5433,Z1972,Z1972⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6270,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z768,Z3824,Z7540,Z768⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z4933 u12 12) u56 56),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2153,(R Z5621 u56 56),Z2153,Z2153⟩,⟨Z2875,Z6456,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u62 (R Z3183 u61 61) 62),Z6612,(R u1 Z101 1)⟩,⟨Z1095,(R Z4173 u56 56),(R Z7780 u108 108),Z1095⟩,⟨(R Z1658 u80 80),Z5097,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5978 u68 68),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u103 Z341 103),Z3465,(R Z6819 u68 68),(R u103 Z341 103)⟩,⟨(R u72 Z1230 72),Z4428,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1850,Z5228,Z1850,Z1850⟩,⟨Z2522,(R Z6142 u108 108),Z2522,Z2522⟩⟩,⟨⟨Z542,Z3665,(R Z7156 u108 108),Z542⟩,⟨Z1368,Z4651,Z1368,Z1368⟩,⟨(R u103 Z2022 103),(R Z5469 u56 56),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2714 113),Z6362,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3877,(R Z7617 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1491 93),(R Z4969 u12 12),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2189,(R Z5676 u56 56),Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z6484,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3012,Z6524,(R u1 Z9 1)⟩,⟨Z928,(R Z4070 u12 12),Z7666,Z928⟩,⟨(R u93 Z1527 93),(R Z4997 u12 12),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2239 u108 108),Z5737,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),(R u124 Z3295 124),Z6656,(R u65 Z221 65)⟩,⟨Z1139,Z4227,Z7845,Z1139⟩,⟨Z1749,Z5137,Z1749,Z1749⟩,⟨(R u109 Z2420 109),(R Z6016 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3534,(R Z6848 u68 68),(R u65 Z446 65)⟩,⟨(R u29 Z1260 29),(R Z4499 u56 56),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1928,Z5262,Z1928,Z1928⟩,⟨(R u113 Z2558 113),Z6202,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z3725,Z7333,(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1408,Z4706,Z1408,Z1408⟩,⟨(R u103 (R u72 Z2063 72) 103),Z5536,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨(R Z2786 u126 126),Z6401,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3038,Z6554,(R u65 Z31 65)⟩,⟨Z988,(R Z4099 u12 12),Z7726,Z988⟩,⟨(R u29 Z1568 29),(R (R Z5025 u12 12) u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2305 45),(R Z5785 u56 56),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z282,Z3325,Z6694,Z282⟩,⟨Z1166,Z4326,Z1166,Z1166⟩,⟨(R Z1791 u39 39),(R Z5161 u56 56),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2485 u80 80),Z6054,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z492,Z3579,(R (R Z6867 u68 68) u108 108),Z492⟩,⟨Z1321,(R Z4538 u56 56),Z1321,Z1321⟩,⟨Z1956,(R Z5294 u56 56),Z1956,Z1956⟩,⟨(R u113 Z2605 113),Z6240,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z696,Z3773,Z7501,Z696⟩,⟨Z1445,(R (R Z4917 u12 12) u56 56),Z1445,Z1445⟩,⟨(R u109 Z2121 109),Z5598,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2829 103),Z6432,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 (R Z3102 u108 108) 124),Z6584,(R u65 Z68 65)⟩,⟨(R u84 (R Z1041 u68 68) 84),Z4136,(R Z7751 u108 108),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R u16 Z1623 16),Z5063,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2326 109),(R Z5926 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3413,(R Z6778 u68 68),(R (R Z322 u8 8) u39 39)⟩,⟨Z1197,Z4378,Z1197,Z1197⟩,⟨Z1829,Z5212,Z1829,Z1829⟩,⟨(R u113 Z2509 113),Z6092,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z512,Z3619,Z7008,Z512⟩,⟨Z1350,(R Z4574 u56 56),Z1350,Z1350⟩,⟨Z1976,Z5443,Z1976,Z1976⟩,⟨(R u124 Z2665 124),Z6280,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z774 u80 80),Z3847,Z7544,(R Z774 u80 80)⟩,⟨(R u29 Z1473 29),(R Z4954 u12 12),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2159,(R Z5649 u56 56),Z2159,Z2159⟩,⟨Z2880,Z6462,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3233 u61 61),Z6624,(R u65 Z125 65)⟩,⟨Z1105,Z4187,Z7795,Z1105⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5104,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2360 109),(R Z5986 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3489,(R Z6828 u68 68),(R u103 Z346 103)⟩,⟨(R u84 Z1234 84),Z4435,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z1867 u68 68),Z5234,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2526 49),Z6150,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z546,Z3675,Z7207,Z546⟩,⟨Z1376,(R Z4658 u56 56),Z1376,Z1376⟩,⟨(R u103 Z2026 103),(R Z5490 u56 56),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u62 Z2743 62),Z6370,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3881,Z7633,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1495 93),(R Z4974 u12 12),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2205,Z5701,Z2205,Z2205⟩,⟨(R u113 Z2933 113),Z6489,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3020 u60 60),Z6532,(R u1 Z16 1)⟩,⟨Z954,(R Z4075 u12 12),Z7688,Z954⟩,⟨(R u93 Z1532 93),(R Z5003 u12 12),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2244,(R Z5743 u56 56),Z2244,Z2244⟩⟩,⟨⟨Z244,Z3299,Z6664,Z244⟩,⟨Z1144,Z4236,Z1144,Z1144⟩,⟨Z1759,Z5142,Z1759,Z1759⟩,⟨(R u109 Z2424 109),(R Z6024 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z466,Z3545,(R Z6852 u68 68),Z466⟩,⟨(R u93 Z1281 93),Z4515,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1935,Z5268,Z1935,Z1935⟩,⟨(R u49 Z2577 49),Z6210,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z3735,(R Z7355 u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1412,(R Z4719 u56 56),Z1412,Z1412⟩,⟨(R u72 Z2069 72),Z5546,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2809 u56 56),Z6410,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3080 124),Z6564,(R u1 Z36 1)⟩,⟨(R u84 Z1020 84),(R Z4103 u12 12),(R Z7734 u108 108),(R u84 Z1020 84)⟩,⟨(R u93 Z1582 93),(R Z5041 u12 12),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2314 109),Z5806,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3339,Z6706,(R u72 Z287 72)⟩,⟨Z1172,Z4331,Z1172,Z1172⟩,⟨Z1815,(R Z5174 u56 56),Z1815,Z1815⟩,⟨(R u49 Z2491 49),Z6065,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z499,Z3586,(R Z6877 u68 68),Z499⟩,⟨Z1328,Z4551,Z1328,Z1328⟩,⟨Z1963,(R Z5303 u56 56),Z1963,Z1963⟩,⟨(R u113 Z2615 113),Z6252,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z719 u80 80),Z3797,Z7522,(R Z719 u80 80)⟩,⟨(R u124 Z1449 124),(R Z4924 u12 12),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2136,Z5603,Z2136,Z2136⟩,⟨Z2867,Z6442,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R u109 (R u93 Z3150 93) 109),Z6596,(R Z87 u68 68)⟩,⟨(R u29 Z1051 29),Z4147,Z7761,(R u29 Z1051 29)⟩,⟨Z1628,Z5068,Z1628,Z1628⟩,⟨(R u45 Z2331 45),(R Z5958 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u72 Z329 72),Z3430,(R (R Z6799 u68 68) u108 108),(R u72 Z329 72)⟩,⟨Z1201,Z4402,Z1201,Z1201⟩,⟨Z1833,Z5217,Z1833,Z1833⟩,⟨(R u113 Z2513 113),Z6114,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z531,Z3635,Z7060,Z531⟩,⟨Z1355,Z4595,Z1355,Z1355⟩,⟨(R u103 Z2010 103),Z5457,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z2671 124),Z6292,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 Z787 16),Z3857,Z7577,(R u16 Z787 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z4959 u12 12),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2179,Z5657,Z2179,Z2179⟩,⟨Z2884,(R Z6468 u108 108),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3242,(R Z6632 u108 108),(R u65 Z129 65)⟩,⟨Z1111,Z4198,(R Z7802 u108 108),Z1111⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5110,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2382,(R Z5994 u68 68),Z2382,Z2382⟩⟩,⟨⟨(R u72 Z395 72),Z3496,(R Z6833 u68 68),(R u72 Z395 72)⟩,⟨(R u84 Z1238 84),(R Z4454 u56 56),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1871,Z5240,Z1871,Z1871⟩,⟨(R u49 Z2530 49),Z6166,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z551,Z3691,(R Z7250 u108 108),Z551⟩,⟨Z1383,Z4672,Z1383,Z1383⟩,⟨Z2030,(R Z5505 u56 56),Z2030,Z2030⟩,⟨Z2763,Z6378,Z2763,Z2763⟩⟩,⟨⟨(R Z904 u20 20),Z3885,Z7640,(R Z904 u20 20)⟩,⟨(R u93 Z1499 93),(R Z4980 u12 12),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2211,Z5711,Z2211,Z2211⟩,⟨(R u62 Z2953 62),Z6496,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3028 124),Z6540,(R u65 Z22 65)⟩,⟨(R Z960 u20 20),(R Z4079 u12 12),Z7696,(R Z960 u20 20)⟩,⟨(R u29 Z1554 29),(R (R Z5008 u12 12) u56 56),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5757 u56 56),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩⟩,⟨⟨Z267,(R Z3314 u126 126),Z6674,Z267⟩,⟨Z1148,(R Z4240 u56 56),Z1148,Z1148⟩,⟨Z1763,Z5150,Z1763,Z1763⟩,⟨Z2452,Z6030,Z2452,Z2452⟩⟩,⟨⟨(R Z480 u12 12),Z3563,(R (R Z6856 u68 68) u108 108),(R Z480 u12 12)⟩,⟨(R u93 Z1293 93),Z4519,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1943,Z5276,Z1943,Z1943⟩,⟨(R u49 Z2587 49),Z6218,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3756,Z7373,(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z4907 u12 12),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u72 Z2074 72),(R Z5568 u56 56),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2817,Z6418,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3087 124),Z6570,(R u1 Z40 1)⟩,⟨(R u84 Z1028 84),(R (R Z4108 u12 12) u56 56),Z7739,(R u84 Z1028 84)⟩,⟨(R u93 Z1592 93),(R (R Z5047 u12 12) u56 56),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2318 109),(R Z5839 u56 56),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z291,Z3355,(R Z6730 u68 68),Z291⟩,⟨Z1183,Z4343,Z1183,Z1183⟩,⟨Z1821,Z5182,Z1821,Z1821⟩,⟨(R u49 Z2495 49),Z6072,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z503,Z3593,Z6916,Z503⟩,⟨Z1333,Z4563,Z1333,Z1333⟩,⟨Z1967,Z5420,Z1967,Z1967⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6260,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z724,Z3813,Z7531,Z724⟩,⟨(R u84 Z1453 84),(R Z4928 u12 12),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2147,Z5612,Z2147,Z2147⟩,⟨Z2871,Z6448,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u62 (R Z3179 u61 61) 62),(R Z6604 u108 108),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z4167,Z7775,(R u93 Z1077 93)⟩,⟨Z1654,Z5091,Z1654,Z1654⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5966 u68 68),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3456,(R Z6809 u68 68),(R u103 (R u72 Z333 72) 103)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z4419,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1837,Z5223,Z1837,Z1837⟩,⟨(R u113 Z2517 113),Z6130,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3645,Z7127,(R Z536 u12 12)⟩,⟨Z1360,(R Z4606 u56 56),Z1360,Z1360⟩,⟨(R u103 Z2016 103),Z5463,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2682 49),Z6354,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z3873,Z7596,(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u93 Z1487 93),(R Z4965 u12 12),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2184 u108 108),Z5666,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2890,Z6476,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3260,(R Z6638 u108 108),(R (R Z164 u8 8) u20 20)⟩,⟨Z1119,Z4210,Z7814,Z1119⟩,⟨Z1727,Z5120,Z1727,Z1727⟩,⟨(R u45 Z2394 45),(R (R Z6001 u68 68) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3503,(R Z6840 u68 68),(R (R u72 Z403 72) u80 80)⟩,⟨Z1242,Z4471,Z1242,Z1242⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5247,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2550 113),Z6182,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z559,Z3710,(R Z7277 u108 108),Z559⟩,⟨Z1394,(R Z4679 u56 56),Z1394,Z1394⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5521,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨Z2773,Z6386,Z2773,Z2773⟩⟩,⟨⟨(R u84 Z920 84),Z3922,(R Z7645 u108 108),(R u84 Z920 84)⟩,⟨(R u29 Z1503 29),(R Z4985 u12 12),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2230,Z5718,Z2230,Z2230⟩,⟨(R u124 Z2975 124),Z6504,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2997 u126 126),Z6516,(R u1 Z5 1)⟩,⟨(R u84 Z925 84),(R Z4062 u12 12),Z7654,(R u84 Z925 84)⟩,⟨(R u29 Z1508 29),(R Z4992 u12 12),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2236 u108 108),Z5732,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u1 Z195 1),(R u62 Z3268 62),(R Z6650 u108 108),(R u1 Z195 1)⟩,⟨Z1133,Z4218,(R Z7831 u108 108),Z1133⟩,⟨Z1735,Z5131,Z1735,Z1735⟩,⟨(R u109 Z2411 109),(R Z6010 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3528,(R Z6845 u68 68),(R u65 Z434 65)⟩,⟨(R u72 Z1247 72),Z4495,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z1924,Z5258,Z1924,Z1924⟩,⟨(R u113 Z2555 113),Z6194,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z564,Z3719,Z7324,Z564⟩,⟨Z1403,(R Z4694 u56 56),Z1403,Z1403⟩,⟨(R u103 (R u72 Z2060 72) 103),Z5532,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨Z2783,Z6397,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u124 Z3033 124),Z6548,(R u65 Z27 65)⟩,⟨(R u84 Z972 84),(R Z4094 u12 12),(R Z7715 u108 108),(R u84 Z972 84)⟩,⟨(R u29 Z1565 29),(R Z5022 u12 12),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2301 45),Z5774,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u72 Z276 72),Z3321,Z6684,(R u72 Z276 72)⟩,⟨Z1160,Z4318,Z1160,Z1160⟩,⟨(R Z1787 u39 39),Z5158,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2482 u108 108),Z6048,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z488,Z3574,(R (R Z6864 u68 68) u108 108),Z488⟩,⟨Z1311,Z4534,Z1311,Z1311⟩,⟨Z1949,Z5284,Z1949,Z1949⟩,⟨(R u113 Z2602 113),Z6230,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3765,Z7391,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1442,(R Z4912 u12 12),Z1442,Z1442⟩,⟨(R u109 Z2110 109),Z5587,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2822,Z6428,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 (R Z3099 u108 108) 124),Z6578,(R u1 Z45 1)⟩,⟨(R u84 (R Z1038 u68 68) 84),Z4124,Z7747,(R u84 (R Z1038 u68 68) 84)⟩,⟨Z1606,Z5060,Z1606,Z1606⟩,⟨(R u109 Z2323 109),(R Z5859 u56 56),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z314,Z3382,(R Z6769 u68 68),Z314⟩,⟨Z1193,(R Z4356 u56 56),Z1193,Z1193⟩,⟨Z1826,Z5209,Z1826,Z1826⟩,⟨(R u113 Z2506 113),Z6084,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z509,Z3614,Z6971,Z509⟩,⟨Z1347,Z4571,Z1347,Z1347⟩,⟨Z1973,Z5434,Z1973,Z1973⟩,⟨(R u124 Z2659 124),Z6272,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z771 u80 80),Z3825,Z7541,(R Z771 u80 80)⟩,⟨(R u124 Z1458 124),(R Z4936 u12 12),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2156,(R Z5634 u56 56),Z2156,Z2156⟩,⟨Z2876,Z6458,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3211,Z6614,(R u1 Z102 1)⟩,⟨Z1096,(R Z4174 u56 56),(R Z7781 u108 108),Z1096⟩,⟨Z1659,(R Z5098 u56 56),Z1659,Z1659⟩,⟨(R u109 Z2356 109),(R Z5980 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3470,(R Z6820 u68 68),(R u103 Z342 103)⟩,⟨Z1231,Z4430,Z1231,Z1231⟩,⟨Z1856,Z5229,Z1856,Z1856⟩,⟨(R u49 Z2523 49),(R Z6144 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z543,Z3668,(R Z7157 u108 108),Z543⟩,⟨Z1369,Z4652,Z1369,Z1369⟩,⟨(R u103 Z2023 103),Z5474,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2720 113),Z6364,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3878,Z7625,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1492 93),(R Z4970 u12 12),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2197,(R Z5689 u56 56),Z2197,Z2197⟩,⟨(R u113 Z2921 113),Z6485,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3016,Z6528,(R u1 Z11 1)⟩,⟨Z934,(R Z4071 u12 12),(R Z7672 u108 108),Z934⟩,⟨(R u93 Z1528 93),(R (R Z4998 u12 12) u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2240 u108 108),Z5738,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u65 Z226 65),(R u124 Z3296 124),Z6658,(R u65 Z226 65)⟩,⟨Z1140,Z4231,Z7846,Z1140⟩,⟨Z1751,Z5138,Z1751,Z1751⟩,⟨(R u109 Z2421 109),(R Z6018 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3536,(R (R Z6849 u68 68) u108 108),(R u65 Z447 65)⟩,⟨(R u29 Z1261 29),(R Z4500 u56 56),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1930,Z5263,Z1930,Z1930⟩,⟨Z2574,Z6204,Z2574,Z2574⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3729,Z7342,(R (R Z614 u80 80) u108 108)⟩,⟨Z1409,Z4707,Z1409,Z1409⟩,⟨(R u103 Z2064 103),Z5537,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2787,Z6402,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3041,Z6558,(R u65 Z32 65)⟩,⟨(R u84 Z1016 84),(R Z4100 u12 12),Z7729,(R u84 Z1016 84)⟩,⟨(R u29 Z1569 29),(R Z5028 u12 12),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2306 45),(R Z5798 u56 56),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u72 Z284 72),Z3328,Z6700,(R u72 Z284 72)⟩,⟨Z1167,Z4327,Z1167,Z1167⟩,⟨(R u103 Z1796 103),Z5164,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6058,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z496,Z3581,(R (R Z6868 u68 68) u108 108),Z496⟩,⟨Z1322,(R Z4539 u56 56),Z1322,Z1322⟩,⟨Z1957,Z5297,Z1957,Z1957⟩,⟨(R u113 Z2612 113),Z6242,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z714,Z3793,Z7504,Z714⟩,⟨(R u124 Z1446 124),(R Z4920 u12 12),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2122 109),Z5599,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2830 103),Z6434,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 (R Z3103 u108 108) 124),Z6586,(R u65 Z69 65)⟩,⟨Z1042,Z4139,(R Z7752 u108 108),Z1042⟩,⟨Z1624,Z5064,Z1624,Z1624⟩,⟨(R u109 Z2328 109),Z5930,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3417,(R Z6796 u68 68),(R (R Z323 u8 8) u39 39)⟩,⟨Z1198,Z4382,Z1198,Z1198⟩,⟨Z1830,Z5213,Z1830,Z1830⟩,⟨(R u113 Z2510 113),Z6094,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z524,Z3620,(R Z7021 u108 108),Z524⟩,⟨Z1352,(R Z4575 u56 56),Z1352,Z1352⟩,⟨(R u103 Z2004 103),(R Z5450 u56 56),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2666,Z6284,Z2666,Z2666⟩⟩,⟨⟨Z776,Z3850,Z7545,Z776⟩,⟨(R u29 Z1475 29),(R Z4955 u12 12),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2161,Z5653,Z2161,Z2161⟩,⟨Z2881,Z6464,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3234 u61 61),Z6626,(R u65 Z126 65)⟩,⟨Z1106,Z4194,(R Z7797 u108 108),Z1106⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5106,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2362 109),(R Z5988 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u72 Z382 72),Z3491,(R Z6829 u68 68),(R u72 Z382 72)⟩,⟨(R u72 Z1235 72),Z4443,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5236,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2527 49),Z6152,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z547,Z3677,Z7226,Z547⟩,⟨Z1380,(R Z4659 u56 56),Z1380,Z1380⟩,⟨(R u103 Z2027 103),(R Z5495 u56 56),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u62 Z2752 62),Z6372,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z883,Z3882,Z7635,Z883⟩,⟨(R u93 Z1496 93),(R (R Z4975 u12 12) u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2206,(R Z5704 u56 56),Z2206,Z2206⟩,⟨(R u113 Z2934 113),Z6490,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3021 u60 60),Z6534,(R u1 Z18 1)⟩,⟨(R Z957 u20 20),(R Z4076 u12 12),(R Z7690 u108 108),(R Z957 u20 20)⟩,⟨(R u93 Z1534 93),(R Z5005 u12 12),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2247,(R Z5749 u56 56),Z2247,Z2247⟩⟩,⟨⟨Z247,(R u124 Z3307 124),Z6666,Z247⟩,⟨Z1145,(R Z4237 u56 56),Z1145,Z1145⟩,⟨Z1760,Z5143,Z1760,Z1760⟩,⟨Z2435,(R Z6025 u68 68),Z2435,Z2435⟩⟩,⟨⟨Z469,Z3546,(R Z6853 u68 68),Z469⟩,⟨(R u93 Z1286 93),Z4516,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1936,Z5270,Z1936,Z1936⟩,⟨(R u49 Z2578 49),Z6212,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z618,Z3737,Z7361,Z618⟩,⟨Z1413,(R Z4720 u56 56),Z1413,Z1413⟩,⟨(R u72 Z2071 72),(R Z5547 u56 56),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6412,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3082 124),Z6565,(R u1 Z37 1)⟩,⟨(R u84 Z1022 84),(R Z4104 u12 12),Z7735,(R u84 Z1022 84)⟩,⟨(R u93 Z1583 93),(R Z5042 u12 12),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2315 109),(R Z5807 u56 56),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3351,Z6708,(R u72 Z288 72)⟩,⟨Z1174,Z4332,Z1174,Z1174⟩,⟨Z1818,Z5177,Z1818,Z1818⟩,⟨(R u49 Z2492 49),Z6066,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z500,Z3587,(R Z6880 u68 68),Z500⟩,⟨Z1329,Z4552,Z1329,Z1329⟩,⟨Z1964,Z5306,Z1964,Z1964⟩,⟨(R u113 Z2616 113),Z6254,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z720 u80 80),Z3799,Z7523,(R Z720 u80 80)⟩,⟨(R u84 Z1450 84),(R Z4925 u12 12),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2138,(R Z5604 u56 56),Z2138,Z2138⟩,⟨Z2868,Z6444,Z2868,Z2868⟩⟩⟩,⟨⟨⟨Z88,(R u109 (R u93 Z3151 93) 109),Z6597,Z88⟩,⟨Z1065,Z4148,Z7767,Z1065⟩,⟨Z1645,(R Z5069 u56 56),Z1645,Z1645⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5960 u68 68),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3451,(R Z6801 u68 68),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1203,Z4403,Z1203,Z1203⟩,⟨Z1834,(R Z5218 u56 56),Z1834,Z1834⟩,⟨(R u113 Z2514 113),Z6116,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3639,Z7087,(R Z533 u12 12)⟩,⟨Z1356,Z4599,Z1356,Z1356⟩,⟨(R u103 Z2012 103),Z5458,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6350,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u16 Z793 16),Z3861,Z7587,(R u16 Z793 16)⟩,⟨(R u93 Z1484 93),(R Z4960 u12 12),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2180,(R Z5659 u56 56),Z2180,Z2180⟩,⟨Z2886,Z6470,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3246,(R Z6633 u108 108),(R u65 Z130 65)⟩,⟨Z1112,Z4202,Z7807,Z1112⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5111 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2383 45),(R Z5996 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z3498,(R Z6834 u68 68),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨(R u84 (R u72 Z1239 72) 84),(R Z4455 u56 56),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u45 Z1879 45),Z5241,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2531 49),Z6168,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z555,Z3694,(R Z7258 u108 108),Z555⟩,⟨Z1384,Z4675,Z1384,Z1384⟩,⟨Z2041,Z5510,Z2041,Z2041⟩,⟨Z2764,Z6380,Z2764,Z2764⟩⟩,⟨⟨(R Z905 u20 20),Z3886,Z7642,(R Z905 u20 20)⟩,⟨Z1500,(R Z4981 u12 12),Z1500,Z1500⟩,⟨Z2212,Z5712,Z2212,Z2212⟩,⟨(R u62 Z2964 62),Z6498,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3029 124),(R Z6541 u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z967 84),(R Z4080 u12 12),(R Z7698 u108 108),(R u84 Z967 84)⟩,⟨(R u29 Z1555 29),(R Z5011 u12 12),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5768,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩⟩,⟨⟨(R Z268 u8 8),Z3317,Z6678,(R Z268 u8 8)⟩,⟨Z1152,Z4250,Z1152,Z1152⟩,⟨Z1765,Z5151,Z1765,Z1765⟩,⟨(R u16 Z2453 16),Z6034,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R Z482 u12 12),Z3564,(R Z6857 u68 68),(R Z482 u12 12)⟩,⟨(R u93 Z1299 93),Z4527,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1945,Z5278,Z1945,Z1945⟩,⟨(R u49 Z2588 49),Z6220,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3758,Z7376,(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z4908 u12 12),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u72 Z2075 72),(R Z5573 u56 56),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2818,Z6420,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3089 124),Z6572,(R u1 Z41 1)⟩,⟨(R u84 Z1030 84),(R Z4118 u12 12),Z7740,(R u84 Z1030 84)⟩,⟨(R u93 Z1593 93),(R Z5050 u12 12),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2319 109),(R Z5843 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z292,Z3357,(R Z6747 u68 68),Z292⟩,⟨Z1187,Z4347,Z1187,Z1187⟩,⟨Z1822,(R Z5183 u56 56),Z1822,Z1822⟩,⟨(R u49 Z2496 49),(R Z6074 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z504,Z3594,Z6931,Z504⟩,⟨Z1335,Z4564,Z1335,Z1335⟩,⟨Z1968,Z5422,Z1968,Z1968⟩,⟨(R (R Z2651 u20 20) u56 56),Z6262,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u16 Z729 16),Z3816,(R Z7532 u108 108),(R u16 Z729 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z4930 u12 12),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2150,(R Z5613 u56 56),Z2150,Z2150⟩,⟨Z2872,Z6450,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u62 (R Z3180 u61 61) 62),Z6606,(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z4170,(R Z7776 u108 108),(R u93 Z1082 93)⟩,⟨(R Z1655 u80 80),Z5093,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2336 45),(R Z5968 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u72 Z334 72),Z3458,(R (R Z6811 u68 68) u108 108),(R u72 Z334 72)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z4422,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1838,Z5224,Z1838,Z1838⟩,⟨(R u113 Z2518 113),Z6134,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z537 u12 12),Z3647,Z7136,(R Z537 u12 12)⟩,⟨Z1362,(R Z4607 u56 56),Z1362,Z1362⟩,⟨(R u103 Z2019 103),Z5464,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2687 49),Z6356,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z830,Z3874,(R Z7598 u108 108),Z830⟩,⟨(R u93 Z1488 93),(R Z4966 u12 12),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2185 u108 108),Z5667,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2891,Z6478,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3261,(R Z6640 u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨Z1120,Z4211,Z7816,Z1120⟩,⟨Z1729,Z5122,Z1729,Z1729⟩,⟨(R u45 Z2395 45),(R (R Z6002 u68 68) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z3505,(R (R Z6841 u68 68) u108 108),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨(R u72 Z1243 72),Z4474,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z1905 109),Z5249,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2551 113),Z6184,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z560,Z3712,Z7285,Z560⟩,⟨Z1395,(R Z4680 u56 56),Z1395,Z1395⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5522,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2776,Z6388,Z2776,Z2776⟩⟩,⟨⟨(R u84 Z921 84),(R Z4050 u12 12),Z7646,(R u84 Z921 84)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z4986 u12 12),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2232,Z5719,Z2232,Z2232⟩,⟨(R u124 Z2976 124),(R Z6506 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2999,Z6518,(R u1 Z7 1)⟩,⟨Z926,(R Z4063 u12 12),Z7659,Z926⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z4993 u12 12),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2237 u108 108),Z5733,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u1 Z201 1),Z3274,(R Z6652 u108 108),(R u1 Z201 1)⟩,⟨Z1134,Z4219,Z7835,Z1134⟩,⟨Z1736,Z5133,Z1736,Z1736⟩,⟨(R u109 Z2412 109),(R Z6012 u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3531,(R Z6846 u68 68),(R u65 Z440 65)⟩,⟨Z1254,Z4496,Z1254,Z1254⟩,⟨Z1925,Z5259,Z1925,Z1925⟩,⟨(R u113 Z2556 113),Z6198,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z594,Z3722,Z7331,Z594⟩,⟨Z1406,(R Z4695 u56 56),Z1406,Z1406⟩,⟨(R u103 Z2061 103),Z5533,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2784 u126 126),Z6398,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3034 124),Z6550,(R u65 Z28 65)⟩,⟨Z979,(R Z4095 u12 12),(R Z7717 u108 108),Z979⟩,⟨(R u29 Z1566 29),(R Z5023 u12 12),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2302 45),(R Z5779 u56 56),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u72 Z277 72),Z3323,Z6685,(R u72 Z277 72)⟩,⟨Z1161,Z4319,Z1161,Z1161⟩,⟨(R Z1788 u39 39),Z5159,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6050,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z489,Z3575,(R (R Z6865 u68 68) u108 108),Z489⟩,⟨Z1315,Z4535,Z1315,Z1315⟩,⟨Z1950,Z5292,Z1950,Z1950⟩,⟨(R u113 Z2603 113),Z6232,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z671,Z3767,Z7493,Z671⟩,⟨(R u124 Z1443 124),(R Z4915 u12 12),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2115 109),Z5588,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2823 103),Z6429,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3100 124),Z6580,(R u65 Z66 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4132,(R Z7748 u108 108),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1617,Z5061,Z1617,Z1617⟩,⟨(R u109 Z2324 109),(R Z5865 u56 56),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z317,Z3385,(R Z6770 u68 68),Z317⟩,⟨Z1195,Z4367,Z1195,Z1195⟩,⟨Z1827,Z5210,Z1827,Z1827⟩,⟨(R u113 Z2507 113),Z6086,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z510,Z3615,Z6991,Z510⟩,⟨Z1348,Z4572,Z1348,Z1348⟩,⟨Z1974,(R Z5439 u56 56),Z1974,Z1974⟩,⟨(R u84 Z2661 84),Z6274,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z772 u80 80),Z3830,Z7542,(R Z772 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z4952 u12 12),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2157,(R Z5639 u56 56),Z2157,Z2157⟩,⟨Z2877,Z6460,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3216,Z6616,(R u1 Z103 1)⟩,⟨Z1101,(R Z4175 u56 56),Z7789,Z1101⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5101,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2357 109),(R Z5982 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3471,(R (R Z6822 u68 68) u108 108),(R u103 Z344 103)⟩,⟨(R u84 Z1232 84),Z4431,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z1865 u108 108),Z5230,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2524 49),Z6146,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z544,Z3670,Z7165,Z544⟩,⟨Z1370,Z4655,Z1370,Z1370⟩,⟨(R u103 Z2024 103),Z5476,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2731,Z6366,Z2731,Z2731⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3879,Z7626,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1493 93),(R Z4972 u12 12),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2198,(R Z5694 u56 56),Z2198,Z2198⟩,⟨(R u113 Z2927 113),Z6486,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3017,Z6529,(R u1 Z12 1)⟩,⟨Z936,(R Z4072 u12 12),Z7680,Z936⟩,⟨(R u93 Z1529 93),(R Z5001 u12 12),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2241,(R Z5739 u56 56),Z2241,Z2241⟩⟩,⟨⟨(R u65 Z227 65),(R u124 Z3297 124),Z6660,(R u65 Z227 65)⟩,⟨Z1142,Z4234,Z7848,Z1142⟩,⟨Z1755,Z5139,Z1755,Z1755⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6020 u68 68),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z455,Z3538,(R Z6850 u68 68),Z455⟩,⟨(R u29 Z1266 29),Z4511,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1931,(R Z5264 u56 56),Z1931,Z1931⟩,⟨Z2575,(R Z6206 u108 108),Z2575,Z2575⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3732,Z7352,(R (R Z615 u68 68) u108 108)⟩,⟨Z1410,Z4708,Z1410,Z1410⟩,⟨(R u103 (R u72 Z2065 72) 103),(R Z5538 u56 56),(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨Z2802,Z6404,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3051,Z6560,(R u65 Z34 65)⟩,⟨(R u84 Z1017 84),(R Z4101 u12 12),Z7731,(R u84 Z1017 84)⟩,⟨(R u93 Z1580 93),(R Z5037 u12 12),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5802,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u72 Z285 72),Z3333,Z6704,(R u72 Z285 72)⟩,⟨Z1169,Z4328,Z1169,Z1169⟩,⟨(R u103 Z1808 103),Z5172,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6060,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z497,Z3582,(R Z6875 u68 68),Z497⟩,⟨Z1323,(R Z4540 u56 56),Z1323,Z1323⟩,⟨Z1961,(R Z5299 u56 56),Z1961,Z1961⟩,⟨(R u113 Z2613 113),Z6244,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z715,Z3794,Z7514,Z715⟩,⟨(R u84 Z1447 84),(R Z4922 u12 12),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2128 109),Z5601,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2833 103),Z6436,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 (R Z3104 u108 108) 124),Z6588,(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4143,(R Z7753 u108 108),(R u29 Z1044 29)⟩,⟨(R u16 Z1625 16),Z5066,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2329,(R Z5954 u68 68),Z2329,Z2329⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3422,(R Z6797 u68 68),(R (R Z325 u8 8) u39 39)⟩,⟨Z1199,Z4384,Z1199,Z1199⟩,⟨Z1831,Z5215,Z1831,Z1831⟩,⟨(R u113 Z2511 113),Z6098,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z525,Z3632,Z7029,Z525⟩,⟨Z1353,(R Z4576 u56 56),Z1353,Z1353⟩,⟨(R u103 Z2008 103),Z5454,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u84 Z2667 84),Z6288,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u16 Z780 16),Z3854,(R Z7551 u108 108),(R u16 Z780 16)⟩,⟨(R u29 Z1477 29),(R Z4956 u12 12),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2162,Z5654,Z2162,Z2162⟩,⟨Z2882,(R Z6465 u108 108),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3235 u61 61),Z6628,(R u65 Z127 65)⟩,⟨Z1107,Z4195,(R Z7798 u108 108),Z1107⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5108,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2364 109),(R Z5990 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u72 Z383 72),Z3493,(R Z6830 u68 68),(R u72 Z383 72)⟩,⟨Z1236,Z4447,Z1236,Z1236⟩,⟨(R (R Z1869 u68 68) u108 108),Z5237,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u49 Z2528 49),Z6154,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z548,Z3679,Z7243,Z548⟩,⟨Z1381,(R Z4660 u56 56),Z1381,Z1381⟩,⟨(R u103 Z2028 103),Z5498,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u62 Z2754 62),(R Z6374 u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z900,Z3883,(R Z7636 u108 108),Z900⟩,⟨(R u93 Z1497 93),(R Z4978 u12 12),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2209,Z5708,Z2209,Z2209⟩,⟨Z2942,Z6492,Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3023 u60 60),Z6536,(R u65 Z19 65)⟩,⟨(R Z958 u20 20),(R Z4077 u12 12),Z7691,(R Z958 u20 20)⟩,⟨(R Z1552 u126 126),(R Z5006 u12 12),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2253,Z5754,Z2253,Z2253⟩⟩,⟨⟨Z255,(R u124 Z3308 124),Z6668,Z255⟩,⟨Z1146,(R Z4238 u56 56),Z1146,Z1146⟩,⟨Z1761,(R Z5144 u56 56),Z1761,Z1761⟩,⟨(R u16 Z2442 16),(R Z6026 u68 68),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z478,Z3547,(R Z6854 u68 68),Z478⟩,⟨(R u93 Z1287 93),Z4517,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1937,Z5272,Z1937,Z1937⟩,⟨(R u49 Z2579 49),Z6214,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3738,(R Z7363 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,(R Z4904 u12 12),Z1414,Z1414⟩,⟨(R u72 Z2072 72),Z5554,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2815,Z6414,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3083 124),Z6566,(R u1 Z38 1)⟩,⟨(R u84 Z1024 84),(R (R Z4106 u12 12) u56 56),Z7736,(R u84 Z1024 84)⟩,⟨(R u93 Z1590 93),(R (R Z5043 u12 12) u56 56),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2316 109),Z5810,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u72 Z289 72),Z3352,Z6712,(R u72 Z289 72)⟩,⟨Z1180,Z4334,Z1180,Z1180⟩,⟨Z1819,Z5178,Z1819,Z1819⟩,⟨(R u49 Z2493 49),Z6068,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z501,Z3589,(R Z6882 u68 68),Z501⟩,⟨Z1330,Z4554,Z1330,Z1330⟩,⟨Z1965,(R Z5309 u56 56),Z1965,Z1965⟩,⟨(R u113 Z2617 113),Z6256,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z721 u80 80),Z3800,(R Z7524 u108 108),(R Z721 u80 80)⟩,⟨Z1451,(R Z4926 u12 12),Z1451,Z1451⟩,⟨Z2144,Z5607,Z2144,Z2144⟩,⟨Z2869,Z6445,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u62 Z3169 62),Z6600,(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z4151,(R Z7769 u108 108),(R u93 Z1070 93)⟩,⟨Z1650,Z5072,Z1650,Z1650⟩,⟨(R u45 Z2333 45),(R Z5962 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u72 Z331 72),Z3452,(R Z6805 u68 68),(R u72 Z331 72)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4406 u56 56),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1835,Z5221,Z1835,Z1835⟩,⟨(R u113 Z2515 113),Z6118,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z534 u12 12),Z3641,Z7106,(R Z534 u12 12)⟩,⟨Z1357,Z4603,Z1357,Z1357⟩,⟨(R u103 Z2013 103),Z5459,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u84 Z2673 84),Z6352,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z3866,Z7588,(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u93 Z1485 93),(R Z4961 u12 12),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2182,Z5662,Z2182,Z2182⟩,⟨Z2887,Z6472,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3258,(R Z6634 u108 108),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1114,Z4203,Z7810,Z1114⟩,⟨Z1712,Z5114,Z1712,Z1712⟩,⟨(R u45 Z2385 45),(R Z5998 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3500,(R Z6838 u68 68),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R u84 Z1240 84),Z4467,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u45 Z1880 45),Z5242,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2532 49),Z6178,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z556,Z3707,Z7264,Z556⟩,⟨Z1385,Z4676,Z1385,Z1385⟩,⟨(R (R Z2052 u8 8) u39 39),Z5514,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2770,Z6382,Z2770,Z2770⟩⟩,⟨⟨(R Z906 u20 20),(R Z3899 u12 12),Z7643,(R Z906 u20 20)⟩,⟨(R u29 Z1501 29),(R Z4982 u12 12),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2215,(R Z5713 u56 56),Z2215,Z2215⟩,⟨(R u62 Z2965 62),Z6500,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3030 124),(R Z6542 u108 108),(R u65 Z24 65)⟩,⟨(R u84 Z968 84),(R Z4082 u12 12),Z7699,(R u84 Z968 84)⟩,⟨(R u29 Z1556 29),(R Z5016 u12 12),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5769,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩⟩,⟨⟨(R Z269 u8 8),Z3318,Z6680,(R Z269 u8 8)⟩,⟨Z1154,Z4251,Z1154,Z1154⟩,⟨Z1773,Z5152,Z1773,Z1773⟩,⟨(R u16 Z2454 16),Z6036,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R Z483 u12 12),Z3566,(R Z6858 u68 68),(R Z483 u12 12)⟩,⟨Z1304,Z4528,Z1304,Z1304⟩,⟨Z1946,Z5279,Z1946,Z1946⟩,⟨(R u49 Z2589 49),Z6222,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3759,(R Z7382 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z4909 u12 12),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u72 Z2076 72),Z5576,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u103 Z2819 103),(R Z6422 u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3091 124),(R Z6573 u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z1033 84),(R Z4119 u12 12),(R Z7741 u108 108),(R u84 Z1033 84)⟩,⟨(R u93 Z1594 93),(R (R Z5053 u12 12) u56 56),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2320 109),(R Z5849 u56 56),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z293,Z3359,(R (R Z6757 u68 68) u108 108),Z293⟩,⟨Z1190,Z4351,Z1190,Z1190⟩,⟨Z1823,Z5186,Z1823,Z1823⟩,⟨(R u49 Z2497 49),Z6078,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z506,Z3595,Z6951,Z506⟩,⟨Z1341,Z4567,Z1341,Z1341⟩,⟨Z1969,(R Z5427 u56 56),Z1969,Z1969⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6266 u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u16 Z732 16),Z3818,Z7538,(R u16 Z732 16)⟩,⟨(R u124 Z1455 124),(R Z4931 u12 12),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2151,Z5616,Z2151,Z2151⟩,⟨Z2873,Z6452,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u62 (R Z3181 u61 61) 62),Z6608,(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z4171,(R Z7777 u108 108),(R u93 Z1083 93)⟩,⟨(R Z1656 u80 80),Z5095,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5974 u68 68),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3460,(R Z6813 u68 68),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u84 Z1228 84),Z4423,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1845,Z5225,Z1845,Z1845⟩,⟨(R u113 Z2519 113),Z6138,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z539,Z3649,Z7144,Z539⟩,⟨Z1363,(R Z4608 u56 56),Z1363,Z1363⟩,⟨(R u103 Z2020 103),Z5466,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u49 Z2693 49),Z6358,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3875,Z7604,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),(R Z4967 u12 12),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2186 u108 108),(R Z5668 u56 56),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2892,Z6480,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3263,(R Z6644 u108 108),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1124,Z4212,(R Z7825 u108 108),Z1124⟩,⟨Z1730,(R Z5123 u56 56),Z1730,Z1730⟩,⟨(R u45 Z2398 45),(R (R Z6004 u68 68) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z3506,(R Z6842 u68 68),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z4476,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R u109 Z1906 109),Z5251,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2552 113),Z6186,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z561,Z3715,Z7291,Z561⟩,⟨Z1396,Z4691,Z1396,Z1396⟩,⟨(R u103 Z2057 103),Z5527,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2779,Z6390,Z2779,Z2779⟩⟩,⟨⟨(R u84 Z922 84),(R Z4051 u12 12),Z7649,(R u84 Z922 84)⟩,⟨(R u29 Z1505 29),(R (R Z4987 u12 12) u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2233,Z5720,Z2233,Z2233⟩,⟨(R u124 Z2986 124),(R Z6508 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38886 ok38886)
