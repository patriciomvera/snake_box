import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s30242 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157564758318907584) (lf 7969741112153366380552) (lf 57349)) (node (lf 125906229502117) (lf 1080958479508570156) (lf 8707908139066776682552) (lf 125906229502117)) (node (lf 70922862534705) (lf 9297978755151535980574) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852630117) (lf 9372081014206750490710) (lf 7852630117) (lf 7852630117))) (node (node (lf 1122313) (lf 3309873) (lf 90169483231246) (lf 1122313)) (node (lf 846771849111306380) (lf 15033172035) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59929625468997) (lf 954875276826345512) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792478797) (lf 1130504671069667342) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9346855575561) (lf 3309929) (lf 9445795896623801139220) (lf 9346855575561)) (node (lf 1482805) (lf 131951059927056) (lf 1482805) (lf 1482805)) (node (lf 103366625961301253300994070) (lf 9371954890327439704108) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 111225898279995991999184944) (lf 1130533259848810532) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3825393673) (lf 107214597963804) (lf 9076843009546522525732) (lf 3825393673)) (node (lf 106115288719541) (lf 12885426204) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369885) (lf 12214403126) (lf 8389369885) (lf 8389369885)) (node (lf 1040507) (lf 1130522267014070342) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1204363) (lf 3211529) (lf 108860778528776) (lf 1204363)) (node (lf 1035927981531652258) (lf 13087719478) (lf 134153707094086) (lf 1035927981531652258)) (node (lf 1614019) (lf 116558836432926) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 698140414741495816) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3350935) (lf 135249460641806) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 711647907975233552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097415308) (lf 1080987063388209192) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057823949) (lf 1130504671472320532) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731932296) (lf 3277173) (lf 9076689879462610255894) (lf 9731932296)) (node (lf 134702591025317) (lf 95660598951964) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 105564793733166) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662515) (lf 1044926383417786406) (lf 16443662515) (lf 16443662515))) (node (node (lf 221203) (lf 1335324) (lf 108862791794726) (lf 221203)) (node (lf 1548443) (lf 1008922871206674460) (lf 1548443) (lf 1548443)) (node (lf 8523604047) (lf 8265105220901695832128) (lf 8523604047) (lf 8523604047)) (node (lf 9445872513900345131228) (lf 16375832692) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 9445795890026731372552) (lf 4630814725)) (node (lf 57727649128485) (lf 117653516124227) (lf 140751984918616) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 94563234840616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 1044920334828765192) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 3490125) (lf 7969732111551181389844) (lf 95117487743109)) (node (lf 35737416622125) (lf 864770297587630096) (lf 35737416622125) (lf 35737416622125)) (node (lf 8929188018558074372242) (lf 95669054717996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856929839) (lf 1130494776001740822) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117110136283283) (lf 3383707) (lf 91270471270436) (lf 117110136283283)) (node (lf 65424633159703) (lf 864785690750451740) (lf 65424633159703) (lf 65424633159703)) (node (lf 15034163412) (lf 9371900848231422787630) (lf 15034163412) (lf 15034163412)) (node (lf 139104664461525) (lf 138004279394352) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080612369) (lf 86866653634590) (lf 1044936275599491120) (lf 2080612369)) (node (lf 4094074925) (lf 783713199668396062) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942040) (lf 15033172040) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 140204310388927) (lf 7305541231908302716936) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 107761535320076) (lf 2617368583)) (node (lf 1417261) (lf 1335374) (lf 9445831973799331790956) (lf 1417261)) (node (lf 40136939708425) (lf 954862082686615592) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033582820) (lf 891797947766325260) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 81605370723237347941498886) (lf 3440987) (lf 9002839851673342902292) (lf 81605370723237347941498886)) (node (lf 62126769446953) (lf 9371729694952907980816) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704738771093) (lf 1080958476085690412) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773452463) (lf 1130494776941264932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532435) (lf 1080953530431176720) (lf 101166076067876) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 1144009971319816220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 12080185396) (lf 1728715) (lf 1728715)) (node (lf 13798700558169410289718) (lf 1130537659237564472) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 794689) (lf 13086818344) (lf 1153049056546455600) (lf 794689)) (node (lf 8523341879) (lf 8855211861385427648542) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 1144031961552699470) (lf 1876131) (lf 1876131)) (node (lf 70926084087873) (lf 8559964864919107715080) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 548871) (lf 3195139) (lf 828737101985349640) (lf 548871)) (node (lf 1026919682631049378) (lf 1135014320024813612) (lf 127556503011396) (lf 1026919682631049378)) (node (lf 141300197744825) (lf 105563719991326) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564517) (lf 138553498501216) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605864921497911300) (lf 3408183) (lf 7969741115451901263886) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 16107462768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 1144026463994478632) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930605) (lf 16845488142) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175854089) (lf 3244397) (lf 7969732112650693017622) (lf 26939175854089)) (node (lf 64325255864341) (lf 86864103194652) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415315) (lf 8264952088618760306734) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303419363561) (lf 1107975678689460260) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 466965) (lf 13086818332) (lf 972868784883105830) (lf 466965)) (node (lf 12886417590) (lf 112155421147164) (lf 12886417590) (lf 12886417590)) (node (lf 14832804045) (lf 9298167919530025418806) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 1071965573368102982) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597587) (lf 3178765) (lf 127552476479496) (lf 1597587)) (node (lf 26940786663461) (lf 105558351306816) (lf 8781623065464292442182) (lf 26940786663461)) (node (lf 46734412161093) (lf 9298167906335885885470) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 747682759421771784) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957921293) (lf 3178821) (lf 9445705821332718682126) (lf 24740957921293)) (node (lf 131403384971431) (lf 864770297587531792) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920480632667160590) (lf 16107044904) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057627309) (lf 1130512368053829652) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013707411) (lf 3342711) (lf 129752439291926) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 4832165916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603593) (lf 8265060175009817395246) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007157) (lf 1071947981182058534) (lf 2007157) (lf 2007157))) (node (node (lf 1946329101) (lf 138551552344092) (lf 129753513033766) (lf 1946329101)) (node (lf 1564827) (lf 14362001436) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 9298167925027583557696) (lf 17114603743) (lf 17114603743)) (node (lf 9335178535360133824700) (lf 17181925504) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 90169349013516) (lf 13221568645)) (node (lf 31339370061833) (lf 138551552344136) (lf 135255500439656) (lf 31339370061833)) (node (lf 47834057990151) (lf 1080958476085461032) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 1130534357481406472) (lf 15503777959) (lf 15503777959))) (node (node (lf 774698310208405636) (lf 3457359) (lf 747678905225494548) (lf 774698310208405636)) (node (lf 26941189333009) (lf 6420241635954756255760) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135043605) (lf 8264952087519248678956) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438324303) (lf 1130511268676403222) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 116560313360530) (lf 3506559) (lf 9002758795676143108132) (lf 116560313360530)) (node (lf 93696104703966975552176150) (lf 1080958476085461020) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761883) (lf 8855446057362144362542) (lf 761883) (lf 761883)) (node (lf 1135041812513980628) (lf 138005084799024) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 532511) (lf 1008913529518686238) (lf 14496235568) (lf 532511)) (node (lf 8389107757) (lf 918821190502776862) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 1008918473160114252) (lf 843877) (lf 843877)) (node (lf 9445881521099197104318) (lf 639585917098639368) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 127552744914956) (lf 4765048839)) (node (lf 33538393350157) (lf 139651063988302) (lf 33538393350157) (lf 33538393350157)) (node (lf 57730333745221) (lf 864791188308672552) (lf 57730333745221) (lf 57730333745221)) (node (lf 16108036324) (lf 1062934733606715404) (lf 16108036324) (lf 16108036324))) (node (node (lf 87420906365063) (lf 3375457) (lf 9076689878363098628116) (lf 87420906365063)) (node (lf 91882494649641645491191824) (lf 8265006115321614434320) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406036) (lf 8265060173910305767468) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788374702) (lf 1130504672546062372) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 819742003734659206) (lf 1134996725959720976) (lf 107763145932836) (lf 819742003734659206)) (node (lf 1515577) (lf 864791188308672540) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 1135006070466002996) (lf 1663131) (lf 1663131)) (node (lf 140204310323415) (lf 1130512371275055172) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 352291) (lf 131948911853603) (lf 107764488110136) (lf 352291)) (node (lf 12953575607) (lf 783713201815928862) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1144037459110920270) (lf 1892515) (lf 1892515)) (node (lf 141304359002305) (lf 738665108900970504) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1152996279987863560) (lf 1138821)) (node (lf 1368103) (lf 1080959579020197934) (lf 135253084520516) (lf 1368103)) (node (lf 1153027620231151800) (lf 8855355976573503766558) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 139654083887216) (lf 15638241477) (lf 15638241477))) (node (node (lf 9195012228) (lf 3522871) (lf 1044913185855242254) (lf 9195012228)) (node (lf 34637904994343) (lf 1135039060579942512) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629957) (lf 139646433083432) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 1130538755930636302) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3288473613) (lf 3244399) (lf 7969741119849947774998) (lf 3288473613)) (node (lf 93091568025198314593222676) (lf 864777994168942620) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881943) (lf 7896026214343152943150) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507124990184) (lf 828753601303609382) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5973155861) (lf 13086867484) (lf 1098969576328527910) (lf 5973155861)) (node (lf 516147) (lf 1135019264605519900) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 12885491776) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 14496784472) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409359877) (lf 3211535) (lf 135249057988616) (lf 1409359877)) (node (lf 31339370061863) (lf 1008913531800387648) (lf 9445777909713082318918) (lf 31339370061863)) (node (lf 97926681115943859833552900) (lf 138549069316126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 1130504670667014152) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217805837) (lf 3342661) (lf 6789077440436839301140) (lf 42334217805837)) (node (lf 131404458745999) (lf 9663905808) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 17046683688) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 1130533258775068692) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 140747555733526) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 123151745089564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 954858784151945262) (lf 5973401673) (lf 5973401673)) (node (lf 68727329169461) (lf 138001057775664) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664369572064459407374) (lf 107212987236382) (lf 8560262118987189125158) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 1144037459110920220) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 9372026958916594040896) (lf 17114587295) (lf 17114587295)) (node (lf 69826975227967) (lf 1130538760896692312) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 891789696731316236) (lf 11074183301)) (node (lf 1400875) (lf 954875284275494988) (lf 140753327095916) (lf 1400875)) (node (lf 127008023044231) (lf 819750793317302312) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129453998121) (lf 738675560435449868) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918828891447050372) (lf 3391829) (lf 828743699055116308) (lf 918828891447050372)) (node (lf 62125695688721) (lf 94567664025616) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311307530437) (lf 8264961094718503436332) (lf 119311307530437) (lf 119311307530437)) (node (lf 110620845065368920025317422) (lf 972862741730230294) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2080563219) (lf 107212047613968) (lf 11006246948) (lf 2080563219)) (node (lf 135802102669491) (lf 864786790262095900) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810643) (lf 131953073193006) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 1130512370469748792) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 237585) (lf 13087522846) (lf 16509747248) (lf 237585)) (node (lf 16980123837) (lf 1080950779504033822) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 9371954907919625748556) (lf 876647) (lf 876647)) (node (lf 70927023841377) (lf 6789068426640514777096) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13355786375) (lf 3408175) (lf 8707836057283482812428) (lf 13355786375)) (node (lf 90673421238059478307651620) (lf 1135023662652096579) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 12214255656) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 698140415144149006) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 3162467) (lf 134150351650836) (lf 96217938911367)) (node (lf 3691421747) (lf 112159850332176) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1080958476085739564) (lf 1761367) (lf 1761367)) (node (lf 62129856946281) (lf 11006148635) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419851398) (lf 107212987154460) (lf 129753378816036) (lf 963870386419851398)) (node (lf 35737953558569) (lf 12214255644) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321741) (lf 123157382692916) (lf 6510321741) (lf 6510321741)) (node (lf 1144050111280365782) (lf 1130522266879852612) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1400995) (lf 138549404860456) (lf 127555697705016) (lf 1400995)) (node (lf 12819292335) (lf 9297942726354516951070) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 117661971955796) (lf 1990851) (lf 1990851)) (node (lf 141304224686305) (lf 7969732104954111623176) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 107761266884616) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1144021519413788718) (lf 118760544075846) (lf 88859811120685952352403462)) (node (lf 565315) (lf 963857187447881758) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 698134917183275016) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3440955) (lf 118756785979406) (lf 9597722763)) (node (lf 61026049777679) (lf 17046986878) (lf 61026049777679) (lf 61026049777679)) (node (lf 990904631520952460) (lf 1135023662652096552) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057873069) (lf 747682760227078164) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79724123619464) (lf 3408241) (lf 107762206408726) (lf 79724123619464)) (node (lf 134702322573477) (lf 1080950779503951900) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 864786791201767470) (lf 135804116164759) (lf 135804116164759)) (node (lf 1990771) (lf 891803996086911014) (lf 1990771) (lf 1990771))) (node (node (lf 5973155849) (lf 123156241842204) (lf 7969822193439333613606) (lf 5973155849)) (node (lf 94905178124558540946620442) (lf 639004) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 1080969471202017344) (lf 6510338079) (lf 6510338079)) (node (lf 114852565098911132447113276) (lf 15838961772) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 8781695088973470040072) (lf 2483134469)) (node (lf 57728185999399) (lf 13087801408) (lf 127557845188696) (lf 57728185999399)) (node (lf 1026937276964839618) (lf 819749693805658152) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577798375) (lf 1130512367248523272) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136398098436) (lf 3293511) (lf 738671705970737172) (lf 81000834017453136398098436)) (node (lf 1071961176664260750) (lf 8264852992934283558928) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 783720898397323308) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368015970476) (lf 1130538756333289492) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3557007381) (lf 3473789) (lf 9445795897723312766998) (lf 3557007381)) (node (lf 65424767508503) (lf 139646432772124) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622509781) (lf 11677581358) (lf 123709622509781) (lf 123709622509781)) (node (lf 13724936101521842143284) (lf 1269808) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 999903581552459926) (lf 864780749256523806) (lf 9445777892120896274470) (lf 999903581552459926)) (node (lf 9224227824150015983770) (lf 16912449564) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490649) (lf 13690830920) (lf 141302345490649) (lf 141302345490649)) (node (lf 115457101795695841518534718) (lf 1099005862830047336) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1105927) (lf 3326245) (lf 1152998479011119116) (lf 1105927)) (node (lf 15772000427) (lf 1135019269370642508) (lf 140753998184566) (lf 15772000427)) (node (lf 1035945575395639430) (lf 963865983540641832) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282128667113555558440) (lf 137998104920076) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43432789811215) (lf 3473751) (lf 101165002326036) (lf 43432789811215)) (node (lf 35737416605713) (lf 783705505234534416) (lf 35737416605713) (lf 35737416605713)) (node (lf 134705007239381) (lf 8855301941074556616748) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203907735783) (lf 1130534358420930582) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838921751) (lf 783715955024183312) (lf 1071946878650023972) (lf 5838921751)) (node (lf 135802102669463) (lf 1008901980485435420) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 100067638165556) (lf 1827027) (lf 1827027)) (node (lf 65428660084791) (lf 1130531062167699512) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 6509797393) (lf 94568939094056) (lf 1071975465952673840) (lf 6509797393)) (node (lf 4362592311) (lf 6715389548831227346974) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 14227767374) (lf 1892581) (lf 1892581)) (node (lf 70927023611969) (lf 6789077433839769534472) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11208417415) (lf 3522863) (lf 9445795892225754628108) (lf 11208417415)) (node (lf 130303739125901) (lf 14362894422) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 5235081256) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1130494775464869902) (lf 16040943787) (lf 16040943787))) (node (node (lf 783713206245908618) (lf 3342691) (lf 9002983966861419020308) (lf 783713206245908618)) (node (lf 16308936883) (lf 1143993478645661712) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003847) (lf 8855401020266358947884) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129722695729) (lf 1130522264732368932) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5972877333) (lf 107213926793244) (lf 140748495257636) (lf 5972877333)) (node (lf 4362543157) (lf 954868679756480540) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 139650057355316) (lf 8389369941) (lf 8389369941)) (node (lf 1144050110474928310) (lf 13288128539) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88255274378863047984037892) (lf 918828892922937388) (lf 135252279214136) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 9297969747952281223198) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 131955757547606) (lf 7315726437) (lf 7315726437)) (node (lf 1157564759124345056) (lf 9445471630853560107016) (lf 1157564759124345056) (lf 1157564759124345056)))))) (node (node (node (node (node (lf 90117) (lf 1157563658807279808) (lf 8560036922513145774088) (lf 90117)) (node (lf 125905692565637) (lf 1080971124496269356) (lf 108864805060676) (lf 125905692565637)) (node (lf 8657575993) (lf 7527136360068471586846) (lf 8657575993) (lf 8657575993)) (node (lf 7315693637) (lf 131956428636256) (lf 7315693637) (lf 7315693637))) (node (node (lf 4899086345) (lf 3326257) (lf 8560027918612425900046) (lf 4899086345)) (node (lf 1062952877763674276) (lf 15033983072) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 1008918473160097832) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478765) (lf 882790748645785614) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1140973581) (lf 3342697) (lf 9445804903823055896596) (lf 1140973581)) (node (lf 64324987412517) (lf 9298239956233342550032) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 131952938975276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577380161132323242032) (lf 1071946881670430756) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5972877321) (lf 105564055535644) (lf 9445777891021384646692) (lf 5972877321)) (node (lf 105565532897460) (lf 1135012667535654940) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305045) (lf 8265060179407863906358) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 1044943975603830854) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335435) (lf 3227913) (lf 7969885227341442498568) (lf 1335435)) (node (lf 1035923583015338118) (lf 107215269199936) (lf 135253218738246) (lf 1035923583015338118)) (node (lf 1630403) (lf 8855401012569777553438) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1130485978969063432) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 140747018862606) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 79167521783824) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 15033172008) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823917) (lf 882790749048438804) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1543675923) (lf 3309941) (lf 9445624760937472376854) (lf 1543675923)) (node (lf 134702591025301) (lf 98959536488476) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 9371810776238875213870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 1130531060959739942) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302683) (lf 548892) (lf 8560181054193896308774) (lf 1302683)) (node (lf 2056381) (lf 14227767324) (lf 2056381) (lf 2056381)) (node (lf 6375989279) (lf 117660629778496) (lf 6375989279) (lf 6375989279)) (node (lf 9445872513900345131196) (lf 16846323828) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 78074720927756) (lf 9463472261)) (node (lf 31338833158153) (lf 131954482479176) (lf 129757942218856) (lf 31338833158153)) (node (lf 1630279) (lf 954857684640038952) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1130531058946473992) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 3359055) (lf 8560027921910960783380) (lf 112709673787525)) (node (lf 26941189365777) (lf 79169669365776) (lf 26941189365777) (lf 26941189365777)) (node (lf 1744981) (lf 7084360466799689891884) (lf 1744981) (lf 1744981)) (node (lf 69826572574799) (lf 85222217875478) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283269) (lf 3408255) (lf 7969741127546529169444) (lf 117110136283269)) (node (lf 93694038668630720082395158) (lf 918828887084204060) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778333) (lf 8855401021365870575662) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 138004547862576) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 4362330141) (lf 107212987547678) (lf 1062950674377408560) (lf 4362330141)) (node (lf 4094074909) (lf 819741997224230942) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668572) (lf 16107044936) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099734106334) (lf 76974940848136) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 9445615748240659480588) (lf 4764852231)) (node (lf 26941055131661) (lf 639043) (lf 9445840982098098176110) (lf 26941055131661)) (node (lf 57730333745223) (lf 1008905279020367912) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957033582820) (lf 10403020812) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 81605370723245044590043142) (lf 3473755) (lf 107762072190996) (lf 81605370723245044590043142)) (node (lf 62125695639569) (lf 7822230214356251344912) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704470204565) (lf 11543314476) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144046262788374758) (lf 90170355744804) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 100615985488007) (lf 1080971122617221136) (lf 7969822192339821985828) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 864790088797028380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 112162266251316) (lf 2056403) (lf 2056403)) (node (lf 113039213249465437307715638) (lf 1130538758749208632) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10625756967207314882576) (lf 112155286634531) (lf 1153051255569743920) (lf 10625756967207314882576)) (node (lf 4228243487) (lf 94568603549726) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1080987063388209230) (lf 1925351) (lf 1925351)) (node (lf 14167680482238421401664) (lf 8781325793804024987656) (lf 14167680482238421401664) (lf 14167680482238421401664))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 9127198728) (lf 155659)) (node (lf 1026915284114751620) (lf 864786796906020910) (lf 129755526299716) (lf 1026915284114751620)) (node (lf 141300197728441) (lf 10603790366) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 139653010145376) (lf 6778560549) (lf 6778560549))) (node (node (lf 79174032212100) (lf 3424567) (lf 8560036925811680657422) (lf 79174032212100)) (node (lf 1062952877763625100) (lf 16107044931) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 123151745400872) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 1062934733740933134) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3288473615) (lf 3309933) (lf 8560027923010472411158) (lf 3288473615)) (node (lf 64324987297813) (lf 774706000279355420) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 98967723868206) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419347177) (lf 1130538757407031332) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 729109) (lf 112155286855708) (lf 1044926379994775590) (lf 729109)) (node (lf 12886417588) (lf 1008918473160097820) (lf 12886417588) (lf 12886417588)) (node (lf 16980353237) (lf 9371954895824997842998) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 1130534361642156102) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 129751499767816) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 107215269249088) (lf 9445705852119044259910) (lf 31338833174565)) (node (lf 97926681115943860034904130) (lf 131951999451166) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986864231) (lf 1130494775062216712) (lf 7986864231) (lf 7986864231))) (node (node (lf 42333143965709) (lf 3195205) (lf 9445777878926756741134) (lf 42333143965709)) (node (lf 131403384971407) (lf 79169669267472) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879339945998) (lf 1135039055815114792) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127590605) (lf 10403086356) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161191059) (lf 3449251) (lf 130851950936086) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 112155286634524) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401685) (lf 112161863598126) (lf 5973401685) (lf 5973401685)) (node (lf 68727329415253) (lf 1130534359494672422) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 85837127663780156267462668) (lf 139646432993308) (lf 130853024677926) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 1135024762163740700) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 9371954901322555981888) (lf 15101321375) (lf 15101321375)) (node (lf 2089087) (lf 1044953871208480856) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3473695) (lf 7969732107153134878732) (lf 10000375941)) (node (lf 57728186064937) (lf 139651063988296) (lf 140753058660456) (lf 57728186064937)) (node (lf 98531217785703672605851654) (lf 11543085096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 1130537656016338952) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918813498284261508) (lf 3490127) (lf 6789149498030877360148) (lf 918813498284261508)) (node (lf 62125695688745) (lf 7084324422609508073488) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400632900) (lf 98967589650476) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 61030076637231) (lf 891797948437413910) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 954862087049461892) (lf 3539327) (lf 9076545771971115532324) (lf 954862087049461892)) (node (lf 93696104730989123407757334) (lf 11543085084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680011) (lf 123156980039726) (lf 680011) (lf 680011)) (node (lf 1135041812513980596) (lf 882806692436803640) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 794655) (lf 1080971123556745246) (lf 15570108464) (lf 794655)) (node (lf 8389107741) (lf 86866653413406) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 13690847308) (lf 942181) (lf 942181)) (node (lf 9408965512754617893054) (lf 78074452492296) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 129751768203276) (lf 9597689991)) (node (lf 59926672416781) (lf 1008922877850550356) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166948361) (lf 100060390408232) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 1130533258238197772) (lf 1925227) (lf 1925227))) (node (node (lf 96216999387271) (lf 3408225) (lf 9445624759837960749076) (lf 96216999387271)) (node (lf 91882494649641645491159056) (lf 105562780467216) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9002984002601856041108) (lf 112161729380396) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144046262788341934) (lf 882795697320525860) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 963857191810515078) (lf 1135014318145765392) (lf 108862657576996) (lf 963857191810515078)) (node (lf 35737953558581) (lf 954863182198259740) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 8265096207105371308084) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323383) (lf 13154607172) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 417827) (lf 131952334995496) (lf 9445615772429915291704) (lf 417827)) (node (lf 12953575599) (lf 7895990176750040891422) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 16107044942) (lf 1990891) (lf 1990891)) (node (lf 141304358904033) (lf 6789140484234552836104) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 101164197019656) (lf 1204357)) (node (lf 30239724216359) (lf 11678277678) (lf 140750642741316) (lf 30239724216359)) (node (lf 140750441922748) (lf 112160789856286) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241445) (lf 9372081028500401651824) (lf 15638241445) (lf 15638241445))) (node (node (lf 9664798854) (lf 3309881) (lf 1152999578522746894) (lf 9664798854)) (node (lf 26941189316623) (lf 16912769148) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 1008922871206674472) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623227781164) (lf 698140415546802196) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 3288473609) (lf 3285391) (lf 8560036930209727168534) (lf 3288473609)) (node (lf 101716973740197) (lf 918821190502694940) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 8264961095818015064110) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753663541484) (lf 1130504672680280102) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 466953) (lf 116561319460892) (lf 1107976775717486630) (lf 466953)) (node (lf 516139) (lf 1144026463994478620) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 8265060184905422045248) (lf 6510338135) (lf 6510338135)) (node (lf 114852675792889672658419772) (lf 16846094424) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483101701) (lf 3244303) (lf 140746616209416) (lf 2483101701)) (node (lf 26940786663433) (lf 1080969474624847936) (lf 9445795924111591833670) (lf 26940786663433)) (node (lf 125908377247941) (lf 139648580960286) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 882790748243132424) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000833945388945089052676) (lf 3162439) (lf 7305586274501646270484) (lf 81000833945388945089052676)) (node (lf 855780147877691534) (lf 711647908646338576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7718232147) (lf 1144052852273938472) (lf 7718232147) (lf 7718232147)) (node (lf 9298240007368016167116) (lf 1071941933398343700) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 3391869) (lf 8560262110191096102934) (lf 1220629)) (node (lf 1499191) (lf 131948911853596) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 963865983540903982) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101522781798452) (lf 138001863180336) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 105014031999119) (lf 774708756708950046) (lf 8781623047872106397734) (lf 105014031999119)) (node (lf 1400987) (lf 16107044892) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 138551351017536) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747998) (lf 1130533264412213352) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 9395634188) (lf 13221666949)) (node (lf 3154485291) (lf 1008918479804039244) (lf 135255903092846) (lf 3154485291)) (node (lf 126458200121538) (lf 864786790262095912) (lf 126458200121538) (lf 126458200121538)) (node (lf 13282160193960349040712) (lf 1130493675819008012) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828891648401540) (lf 3424597) (lf 891794094777827348) (lf 918828891648401540)) (node (lf 35737416605737) (lf 9297933711458680799248) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704738771155) (lf 100067101294636) (lf 134704738771155) (lf 134704738771155)) (node (lf 110621361578709332299202606) (lf 1044920335768289302) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5838659603) (lf 878288798419763216) (lf 972867685371478052) (lf 5838659603)) (node (lf 105015777091751) (lf 918829986595848220) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810635) (lf 138550143057966) (lf 1810635) (lf 1810635)) (node (lf 1135041811574325428) (lf 12349300792) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 532509) (lf 1144001175226966046) (lf 17180917808) (lf 532509)) (node (lf 12685058221) (lf 10603528222) (lf 12685058221) (lf 12685058221)) (node (lf 942183) (lf 131955086458956) (lf 942183) (lf 942183)) (node (lf 70927023841345) (lf 81372987424776) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134610055) (lf 3440943) (lf 9445705820233207054348) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 1135023667417153620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 1135007169977434152) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 1130485979371716622) (lf 15906726091) (lf 15906726091))) (node (node (lf 6420178585566483398790) (lf 3195235) (lf 135249863294996) (lf 6420178585566483398790)) (node (lf 3557187603) (lf 9298077826646756917264) (lf 3557187603) (lf 3557187603)) (node (lf 65426915254343) (lf 11543363628) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946225) (lf 11007123492) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 188437) (lf 10939072540) (lf 130852890460196) (lf 188437)) (node (lf 4362543159) (lf 1135007169977434140) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 9371954894725486215220) (lf 8389402717) (lf 8389402717)) (node (lf 1144050111280365750) (lf 1044942876092203076) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1466531) (lf 783720904101576748) (lf 129754720993336) (lf 1466531)) (node (lf 12819292319) (lf 9371729702649489375262) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 123159530176596) (lf 1990819) (lf 1990819)) (node (lf 141304224686273) (lf 8560027915313891016712) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 8707745983091911983112) (lf 1204359)) (node (lf 100617059360903) (lf 12080930868) (lf 127556637229126) (lf 100617059360903)) (node (lf 581699) (lf 1080950779504345118) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 698136016694919176) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3473723) (lf 127552879132686) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 17046683715) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062962225558880396) (lf 1008923970718318632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127639757) (lf 85222083657748) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 79724123619464) (lf 3457393) (lf 8707745990788493377558) (lf 79724123619464)) (node (lf 103916265447589) (lf 10603446300) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 7896071250339426730030) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913395) (lf 1130512369261789222) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573028832359645192) (lf 123158389325852) (lf 8560118003799113007142) (lf 10330573028832359645192)) (node (lf 1564861) (lf 138546787237916) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 12885540928) (lf 6376054863) (lf 6376054863)) (node (lf 141304224719085) (lf 16846258284) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 9003056017858387312648) (lf 4630618117)) (node (lf 57727112241161) (lf 1144019869408149568) (lf 129756868477016) (lf 57727112241161)) (node (lf 954875284410613892) (lf 864785690750451752) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257863) (lf 10402988040) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743115) (lf 3342663) (lf 6789140490831622602772) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 86871082516496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 7895990184446622285868) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 738675561106538518) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704491029) (lf 3506557) (lf 9445840933719586553878) (lf 5704491029)) (node (lf 30239992635415) (lf 783720896249823260) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866687700) (lf 1135002771931119662) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664576213) (lf 2056240) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 999903581552459918) (lf 878307491057238046) (lf 9076870032243798425638) (lf 999903581552459918)) (node (lf 1548349) (lf 17046683676) (lf 1548349) (lf 1548349)) (node (lf 141302345474265) (lf 14227767368) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358953199) (lf 1130534364192292972) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 101164465455116) (lf 1006706695)) (node (lf 11745452171) (lf 1144026463994478659) (lf 9076843038133824847960) (lf 11745452171)) (node (lf 1035945575395639430) (lf 1008901980485435432) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960348811304) (lf 828747552983023628) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 43433863553039) (lf 3490135) (lf 7969822183543728963604) (lf 43433863553039)) (node (lf 62126769446957) (lf 7895990169053459496976) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237781) (lf 105564659515436) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192058031) (lf 1098963531296833558) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447049751) (lf 864780748316999696) (lf 1098968476816900132) (lf 47832447049751)) (node (lf 135801968320663) (lf 1080959575597105180) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 7822284277342989189172) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 1071957876786708536) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6510092317) (lf 107213926793256) (lf 1062977062656868400) (lf 6510092317)) (node (lf 4362592303) (lf 7084324430306089467934) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1008923970718318670) (lf 1925349) (lf 1925349)) (node (lf 70926889525345) (lf 7231799291609604079624) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13355901063) (lf 3178801) (lf 9445804899425009385484) (lf 13355901063)) (node (lf 130304812884133) (lf 1135024762163740739) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 117653516124200) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 85221681004558) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783713206245908614) (lf 3178857) (lf 8781695095570539806740) (lf 783713206245908614)) (node (lf 12282388627) (lf 116557896908816) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 117659287601196) (lf 52232641372183) (lf 52232641372183)) (node (lf 70926084186161) (lf 1044925283906158628) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 188425) (lf 95668450738204) (lf 8560262117887677497380) (lf 188425)) (node (lf 3825639465) (lf 963875879145439260) (lf 3825639465) (lf 3825639465)) (node (lf 6241820701) (lf 9372080995515052818484) (lf 6241820701) (lf 6241820701)) (node (lf 9372058511608756486326) (lf 13288824902) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414891845003001860) (lf 918841537910636588) (lf 140749837434936) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 9371756724247253647390) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 9372026971011221946454) (lf 7852597349) (lf 7852597349)) (node (lf 1157564759124345024) (lf 747672308155727880) (lf 1157564759124345024) (lf 1157564759124345024)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 9002758780282980319240) (lf 286725)) (node (lf 125906229436549) (lf 11544059948) (lf 9076689904751377694788) (lf 125906229436549)) (node (lf 8657575985) (lf 864777995108745246) (lf 8657575985) (lf 8657575985)) (node (lf 7315693605) (lf 9298240000213807661152) (lf 7315693605) (lf 7315693605))) (node (node (lf 40134926016521) (lf 3424565) (lf 747675606690611214) (lf 40134926016521)) (node (lf 1062944631225090188) (lf 1135030264486920288) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285601153092) (lf 13690830888) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722662989) (lf 1130512367651176462) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 26939175854093) (lf 3178861) (lf 6789140491931134230550) (lf 26939175854093)) (node (lf 31339638464533) (lf 138548129792016) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511405016791359471638) (lf 138550008840236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192107241) (lf 1130534359360454692) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5973155863) (lf 105557613084700) (lf 828753594659766310) (lf 5973155863)) (node (lf 105565532897460) (lf 1144019866924613660) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305037) (lf 12214452278) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 1062958374113345606) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597579) (lf 3293449) (lf 9445624753240890982408) (lf 1597579)) (node (lf 1035927981061849222) (lf 918839882200670272) (lf 140750776959046) (lf 1035927981061849222)) (node (lf 1663171) (lf 117658348077086) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 738675560167014408) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3408193) (lf 8560262105793049591822) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 774698303697944592) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920488879339946054) (lf 1135030259721961512) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104396091597) (lf 1130511268542185492) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82814444134824463330082835) (lf 3162487) (lf 118757322850326) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 100059182333980) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 954858784151896110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880243) (lf 1062940781927301158) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 1597468) (lf 118758396592166) (lf 1269907)) (node (lf 1564851) (lf 1144030862041055260) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 8855446067257749012544) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345000124) (lf 16510050422) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 9445399575458545303564) (lf 10000343173)) (node (lf 57728185999397) (lf 589891) (lf 130857453863016) (lf 57728185999397)) (node (lf 47834058006599) (lf 963864884028997672) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 1130533257969762312) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552868493) (lf 3408207) (lf 8707601874500905631764) (lf 112711552868493)) (node (lf 62125695688749) (lf 9664004112) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610181) (lf 7527082324569524437036) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574767) (lf 1130504671606538262) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 98966046916740) (lf 3441023) (lf 8560036937906308562980) (lf 98966046916740)) (node (lf 93696104730989123407855654) (lf 963864884028997660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761939) (lf 117659421818926) (lf 761939) (lf 761939)) (node (lf 139104664330421) (lf 130852286480432) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6509813789) (lf 954870333990141982) (lf 13153894448) (lf 6509813789)) (node (lf 8389107765) (lf 864777994169024542) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668568) (lf 16912449608) (lf 140752589668568) (lf 140752589668568)) (node (lf 9445881521099734106302) (lf 6051171642093026263048) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 108861046964236) (lf 2617434119)) (node (lf 26941055082509) (lf 138546787237955) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964745) (lf 1080962874132037672) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638249700) (lf 16845471756) (lf 15638249700) (lf 15638249700))) (node (node (lf 87420906365067) (lf 3490139) (lf 9076680871163843870740) (lf 87420906365067)) (node (lf 91880723694654925561987088) (lf 98965710602256) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834406084) (lf 918828887218683948) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372026984762366017710) (lf 137999715532836) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118208171532423) (lf 10939924496) (lf 8560118002699601379364) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 1008905279020367900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 1008905279020580916) (lf 1728667) (lf 1728667)) (node (lf 140204310421719) (lf 1153022670079524920) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 303139) (lf 123156241842216) (lf 1108016358136594480) (lf 303139)) (node (lf 8523341871) (lf 7084333437505344225310) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 15033172046) (lf 1990887) (lf 1990887)) (node (lf 141304359002353) (lf 9076473698983914684424) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 1044909887320358920) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 95668451000366) (lf 130855037943876) (lf 1026919682161262724)) (node (lf 106115624304824) (lf 918821190637289502) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 9372081019704308629600) (lf 15906709733) (lf 15906709733))) (node (node (lf 79174032212100) (lf 3473719) (lf 9529851918) (lf 79174032212100)) (node (lf 1433647) (lf 16107724912) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 639016) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 1071941932995690510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140957193) (lf 3342701) (lf 747680004737122326) (lf 1140957193)) (node (lf 93089501971846011145191444) (lf 783713199668314140) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881991) (lf 819750794927980590) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153054011731837160) (lf 91269867372582) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3825377289) (lf 112163272884252) (lf 1062940778772693030) (lf 3825377289)) (node (lf 516157) (lf 1080976068271767580) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 131953610063926) (lf 16980353229) (lf 16980353229)) (node (lf 70926889558125) (lf 1130537660177088582) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1089541) (lf 3244301) (lf 130851011411976) (lf 1089541)) (node (lf 22542605918217) (lf 954870336271843392) (lf 8707908146763358076998) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 9298239963929923944478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 85221278351368) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217707533) (lf 3260741) (lf 9076870019049658892302) (lf 42334217707533)) (node (lf 105015105872015) (lf 954842291477118992) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920488879339913230) (lf 1144046255204073512) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127590573) (lf 16845537300) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 3187075) (lf 134150485868566) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 116553870016540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 9298077843139431333934) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329415221) (lf 1130538757541249062) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1302559) (lf 139651063988252) (lf 135251071254566) (lf 1302559)) (node (lf 1466539) (lf 15033171996) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 131954281152576) (lf 17114587351) (lf 17114587351)) (node (lf 70927023792239) (lf 1130533263338471512) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 11074117765) (lf 3490079) (lf 747674507178983436) (lf 11074117765)) (node (lf 57727649128457) (lf 112155421147203) (lf 130857722298476) (lf 57727649128457)) (node (lf 98531217821732469624815622) (lf 1135001672419213352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1130538755527983112) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 3539279) (lf 7969741118750436147220) (lf 7527046280383705464964)) (node (lf 35737416622097) (lf 7527046280379342618640) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762089264516544363790356) (lf 9371756731943835041836) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438094895) (lf 10403102742) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 116560313360516) (lf 3342721) (lf 9445480653445977653284) (lf 116560313360516)) (node (lf 101717107957927) (lf 1135001672419213340) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608356753915930) (lf 9298167915131978907694) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041812513849524) (lf 1130511270958104632) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 4362330129) (lf 10940039198) (lf 15838576688) (lf 4362330129)) (node (lf 12953559221) (lf 963857187447570462) (lf 12953559221) (lf 12953559221)) (node (lf 827459) (lf 117661435084876) (lf 827459) (lf 827459)) (node (lf 2105473) (lf 8559928836122088685576) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3506477) (lf 134149814779916) (lf 10134560903)) (node (lf 59926403915789) (lf 14227767363) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 963870381587218472) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 1071941932861472780) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938927759) (lf 3490145) (lf 127553281785876) (lf 96217938927759)) (node (lf 91882494649641645356941328) (lf 9664266256) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 9003002017000365523092) (lf 9371864818334892130348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144045712696983726) (lf 1130511269615927332) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386419851410) (lf 1144003925214478352) (lf 118758262374436) (lf 963870386419851410)) (node (lf 31339772813353) (lf 963870381587218460) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 116560312827956) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 16845930564) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351843) (lf 1335336) (lf 108863999754296) (lf 1351843)) (node (lf 12953575583) (lf 8855220868584682405918) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 16912449614) (lf 1925315) (lf 1925315)) (node (lf 141304358904001) (lf 7305649318299359805448) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 7969822176946659196936) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1135002774548742190) (lf 8707908145663846449220) (lf 88859811084653856798556166)) (node (lf 140750441922744) (lf 9298077834343338311710) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443613413) (lf 139654889193596) (lf 16443613413) (lf 16443613413))) (node (node (lf 9664798852) (lf 3359035) (lf 101164599672846) (lf 9664798852)) (node (lf 61026184060967) (lf 16912449603) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 1080980466318344232) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 738675560972320788) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79724190736521) (lf 3342703) (lf 101165136543766) (lf 79724190736521)) (node (lf 101716973740181) (lf 86866653331484) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 100067235512366) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753663541480) (lf 882796796832153638) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 729097) (lf 117653516083228) (lf 1153012772662280230) (lf 729097)) (node (lf 516123) (lf 123151745400860) (lf 516123) (lf 516123)) (node (lf 6510338127) (lf 112163071557696) (lf 6510338127) (lf 6510338127)) (node (lf 114852675792889672658288700) (lf 15570526312) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630585349) (lf 3326223) (lf 8560262102494514708488) (lf 4630585349)) (node (lf 57727649128487) (lf 12886237248) (lf 9445804931310846591046) (lf 57727649128487)) (node (lf 117111747289221) (lf 783720896249823272) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 1130511267736879112) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017446539126980612) (lf 3211591) (lf 82473304375316) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 6346391609265000529936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839151123) (lf 7084333445201925619756) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007368016167084) (lf 1098963531162615828) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1946329107) (lf 3416479) (lf 8781623039076013375510) (lf 1946329107)) (node (lf 31339772698647) (lf 327708) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385289) (lf 1008901980485697582) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101522781667380) (lf 108862053597232) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 855771350710796430) (lf 878296495940796446) (lf 8781695105466144456742) (lf 855771350710796430)) (node (lf 2056363) (lf 1135039055815114780) (lf 2056363) (lf 2056363)) (node (lf 6510321753) (lf 139650862661696) (lf 6510321753) (lf 6510321753)) (node (lf 115457138711704186634616894) (lf 1071984265065775208) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 972854491231944716) (lf 13221798021)) (node (lf 11745468587) (lf 1080976073842098252) (lf 140753461313646) (lf 11745468587)) (node (lf 117661100425350) (lf 95662343831592) (lf 117661100425350) (lf 117661100425350)) (node (lf 13282160193960349040680) (lf 747682759690207244) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1171471) (lf 3408215) (lf 9932505108) (lf 1171471)) (node (lf 26941055115281) (lf 7084333429808762830864) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311307530389) (lf 864785691690139692) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203907735787) (lf 1130533258909286422) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3691241495) (lf 774698305241579536) (lf 1044925280483147812) (lf 3691241495)) (node (lf 101717107859607) (lf 95662746484764) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 139649654702126) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 16845832248) (lf 2023543) (lf 2023543))) (node (node (lf 794653) (lf 1144021518340046878) (lf 1044953867785797680) (lf 794653)) (node (lf 16980091061) (lf 1134993975837786142) (lf 16980091061) (lf 16980091061)) (node (lf 942187) (lf 138552156323916) (lf 942187) (lf 942187)) (node (lf 70927023743073) (lf 7969660047360073564168) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 9445777877827245113356) (lf 11208351879)) (node (lf 95119232770189) (lf 14362632278) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181295691) (lf 1008911876090232872) (lf 7181295691) (lf 7181295691)) (node (lf 15906726059) (lf 738675560569667598) (lf 15906726059) (lf 15906726059))) (node (node (lf 711647915559436422) (lf 3228003) (lf 140747421515796) (lf 711647915559436422)) (node (lf 12282405043) (lf 1080943082922950672) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 116559775957036) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913457) (lf 11006861348) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675913) (lf 13086556188) (lf 134151425392676) (lf 1543675913)) (node (lf 3825655849) (lf 918839882200645660) (lf 3825655849) (lf 3825655849)) (node (lf 6510321693) (lf 131953475846196) (lf 6510321693) (lf 6510321693)) (node (lf 1144050111280234678) (lf 1062957274601717828) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1351717) (lf 864785697394393132) (lf 130854232637496) (lf 1351717)) (node (lf 17114325175) (lf 8264952079822667284510) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 131955623329876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224555201) (lf 9002749773083725561864) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 9002893888271801679880) (lf 1335431)) (node (lf 127005875364007) (lf 13087703092) (lf 129755660517446) (lf 127005875364007)) (node (lf 614467) (lf 10603839518) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1130481580922486792) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3506491) (lf 129751902421006) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 17047249022) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097464460) (lf 1080981565829988392) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639725) (lf 137998641790996) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731948684) (lf 3482023) (lf 108861718052886) (lf 9731948684)) (node (lf 103916265447573) (lf 1134993975837704220) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 8265006131814288850990) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 11141341222) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 131952334995484) (lf 107763280150566) (lf 237595)) (node (lf 1548467) (lf 139646433083420) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 1144019866924728384) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653533) (lf 15973179502) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 9076842994153359736840) (lf 2483200005)) (node (lf 31339370061861) (lf 1144021520621748288) (lf 130856380121176) (lf 31339370061861)) (node (lf 1026932878448541828) (lf 94562832187432) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 16845438984) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787531) (lf 3391821) (lf 7305649324896429572116) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 774698303698042896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 8264925065921484406828) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007367613317292) (lf 1130493676490096662) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5704687637) (lf 3539325) (lf 747687701318516772) (lf 5704687637)) (node (lf 65424633258023) (lf 810742494416699420) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564376788) (lf 7896161322331974303790) (lf 14564376788) (lf 14564376788)) (node (lf 139104664576181) (lf 138003205521456) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191210140077751713934) (lf 918821190502998046) (lf 9445840942515679576102) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 1144052852273938460) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942040) (lf 14362001480) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358887647) (lf 1153059509154873452) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 8560117989505461846028) (lf 2617319431)) (node (lf 15772016811) (lf 117653516173379) (lf 9445840970003470270552) (lf 15772016811)) (node (lf 48933166964805) (lf 11677319208) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960214593576) (lf 882790748511567884) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 43433863667727) (lf 3359067) (lf 8560117993903508357140) (lf 43433863667727)) (node (lf 62125695672337) (lf 8855220860888101011472) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704738771141) (lf 9371810775139363586092) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735727) (lf 1130538756467507222) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84023517546408279781031942) (lf 878307490117713936) (lf 1107975676205858852) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 11677319196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 8265006135112823734324) (lf 2056415) (lf 2056415)) (node (lf 13798732086116386390102) (lf 1130534360702631992) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 532497) (lf 95668450738216) (lf 1099005860212703280) (lf 532497)) (node (lf 8523358271) (lf 7527046288075924013086) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 1080981565829988430) (lf 1990885) (lf 1990885)) (node (lf 70926889525313) (lf 82472499068936) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 6125057700878335901710) (lf 13356032135)) (node (lf 130303739076749) (lf 1144031961552699459) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 589864) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 137998239137806) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 3211625) (lf 9076843000750429503508) (lf 783713206178758790)) (node (lf 16308953267) (lf 117657408552976) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 123156845821996) (lf 65426780905495) (lf 65426780905495)) (node (lf 70926084153393) (lf 1130531060825522212) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 466967) (lf 107214061027356) (lf 8707836070477622345764) (lf 466967)) (node (lf 4362543145) (lf 1008911876090232860) (lf 4362543145) (lf 4362543145)) (node (lf 8389369933) (lf 8265006136212335362102) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 16845946950) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414894044026257412) (lf 954870334929666092) (lf 8560262128882793775160) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 8855256897381701435422) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 138552827412566) (lf 7047258181) (lf 7047258181)) (node (lf 1157564759124213952) (lf 6789149491433807593480) (lf 1157564759124213952) (lf 1157564759124213952)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 9076545756577952743432) (lf 548869)) (node (lf 810742502000967812) (lf 13087637548) (lf 118760409858116) (lf 810742502000967812)) (node (lf 96718788228421268288241712) (lf 8855301933377975222302) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564549) (lf 9372026976508780085344) (lf 7852564549) (lf 7852564549))) (node (node (lf 4899282953) (lf 3359031) (lf 91268994875406) (lf 4899282953)) (node (lf 1062952877763674252) (lf 16107044899) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249052438445024641036) (lf 1135019264605519912) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930637) (lf 10403037198) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140973577) (lf 3195245) (lf 90170020102166) (lf 1140973577)) (node (lf 64325255864357) (lf 139647641436176) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748167) (lf 139649520484396) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419363565) (lf 1130537657895387172) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 172041) (lf 107215269134364) (lf 11140464678) (lf 172041)) (node (lf 12416630964) (lf 589852) (lf 12416630964) (lf 12416630964)) (node (lf 16980386013) (lf 123157516910646) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 1130533262130511942) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335443) (lf 3326217) (lf 118756383326216) (lf 1335443)) (node (lf 8486322024707295297670) (lf 105564055650368) (lf 8560262136579375169606) (lf 8486322024707295297670)) (node (lf 1728707) (lf 123155906297886) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1130493675550572552) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143932939) (lf 3547567) (lf 8781623034677966864398) (lf 42333143932939)) (node (lf 96218744414351) (lf 810727101253779472) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322848423038629232654) (lf 1144037459110920232) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104396091565) (lf 891797948303196180) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 3252619) (lf 127553416003606) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 105557411561500) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 11677532206) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 1130533259983028262) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 138546787147804) (lf 127554489745446) (lf 1269899)) (node (lf 1564843) (lf 1008923970718318620) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 123158187999296) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513899808129212) (lf 16846340214) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 6789140486433576091660) (lf 11074084997)) (node (lf 57727112224777) (lf 1597512) (lf 134155988795496) (lf 57727112224777)) (node (lf 56630687948871) (lf 1008900880973791272) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 1071941932593037320) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 3440975) (lf 9002749779680795328532) (lf 112711552835717)) (node (lf 35737416622121) (lf 1134986279256391696) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972254741) (lf 810742496161595436) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856700463) (lf 882790749182656534) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 116558232961156) (lf 3473791) (lf 8781397866791225835556) (lf 116558232961156)) (node (lf 93696104730989123407855638) (lf 1008900880973791260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 9371909855430677545006) (lf 761931) (lf 761931)) (node (lf 134705544077493) (lf 138004682096688) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 253969) (lf 963857187447791646) (lf 13288128560) (lf 253969)) (node (lf 4094009373) (lf 86866250760222) (lf 4094009373) (lf 4094009373)) (node (lf 140752589652184) (lf 17046683720) (lf 140752589652184) (lf 140752589652184)) (node (lf 9445881521099733975230) (lf 6124958618387998687240) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 118756651761676) (lf 4764917767)) (node (lf 59926672416805) (lf 139646433083459) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 12080021544) (lf 57729259986953) (lf 57729259986953)) (node (lf 16108036326) (lf 1044920335097200652) (lf 16108036326) (lf 16108036326))) (node (node (lf 96216999387275) (lf 3318163) (lf 108861583835156) (lf 96216999387275)) (node (lf 91882494582086001678942224) (lf 100065222246416) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8117540287063797563540) (lf 7896125292435443646508) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1080995317913796782) (lf 828752501791981604) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782210711) (lf 13087408144) (lf 8707691955289546227748) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 12080021532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 12080234548) (lf 2056395) (lf 2056395)) (node (lf 140204310421687) (lf 891820488761327684) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 319523) (lf 123158389325864) (lf 1153052355081388080) (lf 319523)) (node (lf 8523341855) (lf 7527055295275178770462) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 1135030259721961550) (lf 1892547) (lf 1892547)) (node (lf 141304359002337) (lf 6125057697579801018376) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1098953083654111240) (lf 1106053)) (node (lf 8412526040113556504708) (lf 107214061289518) (lf 134153572876356) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 8265060166213724373022) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 138554572243056) (lf 16443580645) (lf 16443580645))) (node (node (lf 79174032212100) (lf 3506487) (lf 972855590743572494) (lf 79174032212100)) (node (lf 26941189349415) (lf 1135039058432458864) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871693) (lf 138546787237928) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630956) (lf 1130534357884059662) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 26939175837705) (lf 3162479) (lf 7305658333195195957270) (lf 26939175837705)) (node (lf 93091568025198314593337364) (lf 810734797835190300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653084887) (lf 7822239238048180518958) (lf 135804653084887) (lf 135804653084887)) (node (lf 1153054011731837160) (lf 137999849750566) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5972860937) (lf 5235040284) (lf 1071947978161651750) (lf 5972860937)) (node (lf 499755) (lf 13690830876) (lf 499755) (lf 499755)) (node (lf 1135030266232471756) (lf 1008911876090298432) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 70926889558077) (lf 1130538759688732742) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 872488965) (lf 3162383) (lf 134149546344456) (lf 872488965)) (node (lf 57727112241189) (lf 1008911880586788928) (lf 9076843028238220197958) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 9372026940224896368670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 137997836484616) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932933) (lf 3293509) (lf 9445840929321540042766) (lf 42333143932933)) (node (lf 131403384938639) (lf 1008885487810871312) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 16912449576) (lf 1728595) (lf 1728595)) (node (lf 130307497500845) (lf 1044920335634071572) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 3219847) (lf 135249997512726) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 117653515862044) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 9371864819434403758126) (lf 6510288983) (lf 6510288983)) (node (lf 68727329300533) (lf 101165472088112) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 2080563215) (lf 89620801191966) (lf 140748629475366) (lf 2080563215)) (node (lf 1466523) (lf 1135030259721961500) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 9298239982621621616704) (lf 14967038111) (lf 14967038111)) (node (lf 69826975227999) (lf 1130537661385048152) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 13221601413) (lf 3244321) (lf 828739301008605196) (lf 13221601413)) (node (lf 57728185999369) (lf 954875276826345539) (lf 135255768875116) (lf 57728185999369)) (node (lf 98531217821735768159698950) (lf 1144008871808172072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139051561) (lf 698136016963354636) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 918828891648401546) (lf 3375445) (lf 8781397857995132813332) (lf 918828891648401546)) (node (lf 62126769446959) (lf 8855211853688846254096) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632852) (lf 7084369473998944649260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 110621361578709332567834670) (lf 16845553686) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1237015) (lf 89619861569552) (lf 828752495148138532) (lf 1237015)) (node (lf 101717107957911) (lf 819750793317302300) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827037) (lf 9371954891426951331886) (lf 1827037) (lf 1827037)) (node (lf 1103514964915290292) (lf 891813891691561016) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6510092319) (lf 10603749406) (lf 15972810800) (lf 6510092319)) (node (lf 12953559213) (lf 1008893184392364062) (lf 12953559213) (lf 12953559213)) (node (lf 827427) (lf 123158993305676) (lf 827427) (lf 827427)) (node (lf 70927023841393) (lf 666607514862911496) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 140746884644876) (lf 11208302727)) (node (lf 90671650296583557193433100) (lf 14228676692) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745161) (lf 1008906378532012072) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742795) (lf 698139315632504846) (lf 7315742795) (lf 7315742795))) (node (node (lf 96217938911371) (lf 3514795) (lf 129752305074196) (lf 96217938911371)) (node (lf 1466419) (lf 8855355968876922372112) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 1008900880974069804) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1974385) (lf 1130512369127571492) (lf 1974385) (lf 1974385))) (node (node (lf 963870385950048390) (lf 1144021517400522768) (lf 127554355527716) (lf 963870385950048390)) (node (lf 3825655861) (lf 1008906378532012060) (lf 3825655861) (lf 3825655861)) (node (lf 6510321749) (lf 117659824472116) (lf 6510321749) (lf 6510321749)) (node (lf 135805189939383) (lf 972885282054144068) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368227) (lf 1597480) (lf 118759604551736) (lf 1368227)) (node (lf 17114341567) (lf 95668115193886) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 17046683726) (lf 1925283) (lf 1925283)) (node (lf 141304358772929) (lf 90169080578056) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 8560117987306438590472) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1144009973803499566) (lf 9445795923012080205892) (lf 88859811120682653817520134)) (node (lf 140750441906360) (lf 9371864810638310735902) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906676933) (lf 2056219) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3391803) (lf 108861181181966) (lf 1006739467)) (node (lf 61026184060943) (lf 16913031292) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 14227767336) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057873101) (lf 1130493676355878932) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 79724123619464) (lf 3375473) (lf 8781478923887937257494) (lf 79724123619464)) (node (lf 134702591025331) (lf 1008893184392282140) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415255) (lf 9371765740242601426990) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753663525096) (lf 1130511269750145062) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 729145) (lf 117660831105052) (lf 101166210285606) (lf 729145)) (node (lf 417835) (lf 131948912164892) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 1008911876090347584) (lf 8523620447) (lf 8523620447)) (node (lf 114852675792889672121417788) (lf 16846225512) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3391763) (lf 8781623031379431981064) (lf 1409392645)) (node (lf 31338833174537) (lf 12885450816) (lf 9445840960107865620550) (lf 31338833174537)) (node (lf 125907840311429) (lf 810742494416699432) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 891797947497889800) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017453136398098442) (lf 3227975) (lf 6125057704176870785044) (lf 81000834017453136398098442)) (node (lf 1071952929991475342) (lf 6420178585559972954128) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 7527055302971760164908) (lf 14430150867) (lf 14430150867)) (node (lf 8855504637150434525356) (lf 1130537656821645332) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3556941843) (lf 3441021) (lf 9076843001849941131286) (lf 3556941843)) (node (lf 65424767508519) (lf 138546786926620) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288969) (lf 1080959575597367342) (lf 6510288969) (lf 6510288969)) (node (lf 13724904574675183108148) (lf 138001997414448) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 999886538786652302) (lf 783715955963707422) (lf 9076843010646034153510) (lf 999886538786652302)) (node (lf 2056347) (lf 1144046255204073500) (lf 2056347) (lf 2056347)) (node (lf 12987084341976450695256) (lf 9372081002112122585152) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 115457138711704186097745982) (lf 1130534363923857512) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 1098955282677366796) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 1135019264605519939) (lf 140753863966836) (lf 11611234443)) (node (lf 126457193447558) (lf 95662746484776) (lf 126457193447558) (lf 126457193447558)) (node (lf 108807456308923179341512744) (lf 85221546786828) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 25840603766799) (lf 3424599) (lf 1071938082557001748) (lf 25840603766799)) (node (lf 62125695672361) (lf 783705504831881232) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237829) (lf 8265006130714777223212) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192090799) (lf 1071941933532561430) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838725143) (lf 878296495001272336) (lf 1062939679261065252) (lf 5838725143)) (node (lf 135802102669479) (lf 963865983540641820) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 8264961099116549947444) (lf 1810587) (lf 1810587)) (node (lf 69826975260759) (lf 1130522266074546232) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 4362313745) (lf 94560953106467) (lf 1062968266563715120) (lf 4362313745)) (node (lf 16980091053) (lf 6420241643651337650206) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 139651667968076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70927023743041) (lf 6051207670890045292552) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 9003074034455920082956) (lf 13355835527)) (node (lf 130303739125925) (lf 14362001475) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 12885426216) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 747682759824424974) (lf 16040943819) (lf 16040943819))) (node (node (lf 783705509597364358) (lf 3309923) (lf 8560262109091584475156) (lf 783705509597364358)) (node (lf 12148170899) (lf 9664315408) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 8265105209906579554348) (lf 65426915254295) (lf 65426915254295)) (node (lf 70926084186217) (lf 16845668388) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3825393685) (lf 94568939094044) (lf 135250937036836) (lf 3825393685)) (node (lf 35737953542185) (lf 105558351282204) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820749) (lf 138550545711156) (lf 6241820749) (lf 6241820749)) (node (lf 1112522164304265398) (lf 1071964473856475204) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 29140078370853) (lf 918828887084204067) (lf 134152767569976) (lf 29140078370853)) (node (lf 12819226783) (lf 98966650126366) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 123159664394326) (lf 1876069) (lf 1876069)) (node (lf 141303419248833) (lf 9076536749378697986056) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 9076680864566774104072) (lf 1597575)) (node (lf 819750800901554310) (lf 12215148598) (lf 130855172161606) (lf 819750800901554310)) (node (lf 680003) (lf 1144001175227056158) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 698139315229851656) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3522875) (lf 130851414065166) (lf 11476787339)) (node (lf 91277957880799342247591950) (lf 1144052852273938499) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854107422429315212) (lf 14362001448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 828747553519894548) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731948680) (lf 3195253) (lf 8560181045397803286550) (lf 9731948680)) (node (lf 101716973625493) (lf 94560953106460) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 8855301942174068244526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662547) (lf 16845684774) (lf 16443662547) (lf 16443662547))) (node (node (lf 253979) (lf 131954482479132) (lf 9445615762534310641702) (lf 253979)) (node (lf 1548459) (lf 963886874261880860) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 116561118134336) (lf 6376054815) (lf 6376054815)) (node (lf 141304224653501) (lf 16846274670) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 9445777875628221857800) (lf 4630683653)) (node (lf 26940786647049) (lf 112163272884296) (lf 135254426697816) (lf 26940786647049)) (node (lf 1026937276495052932) (lf 918828887084204072) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 1130522262853320712) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 3457357) (lf 90169885884436) (lf 112711552835723)) (node (lf 26941189365801) (lf 783705503087001616) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 8855220876281263800364) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 747682760361295894) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 3359103) (lf 6789149506826970382372) (lf 46732801187861)) (node (lf 34638307581975) (lf 819749693805658140) (lf 34638307581975) (lf 34638307581975)) (node (lf 15034163414) (lf 116559910174766) (lf 15034163414) (lf 15034163414)) (node (lf 134706483601589) (lf 127553751547952) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 253981) (lf 89620801503262) (lf 12348489776) (lf 253981)) (node (lf 8389140541) (lf 774706000279437342) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095064) (lf 1080987063388209224) (lf 123709958095064) (lf 123709958095064)) (node (lf 140204310388959) (lf 1130538762373087342) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4764803079) (lf 3227943) (lf 8707691942095406694412) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 131948912164931) (lf 9445804952201567518828) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 864790088797028392) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957033582820) (lf 1130511268005314572) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 81604190059559036492267526) (lf 3391835) (lf 8707691946493453205524) (lf 81604190059559036492267526)) (node (lf 35737416572945) (lf 95667175669776) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307415701) (lf 954857684640268332) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773485231) (lf 747687708499165220) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488019) (lf 89619861979152) (lf 1153011673150652452) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 1135002771930857500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 105565196386356) (lf 1826971) (lf 1826971)) (node (lf 13798732086116386390070) (lf 1098979474550980664) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 794641) (lf 107214061027368) (lf 1108013059601662000) (lf 794641)) (node (lf 4228309039) (lf 8264916051025648255006) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 14362001486) (lf 1876163) (lf 1876163)) (node (lf 70926889394241) (lf 7969669054559328321544) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 7305658333200028598407) (lf 3244337) (lf 738668407435853838) (lf 7305658333200028598407)) (node (lf 130304812884109) (lf 15033720928) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551710789) (lf 139646433034280) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712141) (lf 828747553117241358) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1187857) (lf 3228009) (lf 9003074038853966594068) (lf 1187857)) (node (lf 8929043885775664726162) (lf 123154966773776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151174) (lf 9298167914032467279916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577380161132323242088) (lf 1062939682415673380) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 729111) (lf 107214463729692) (lf 8707908128071660404772) (lf 729111)) (node (lf 11511056563710617616424) (lf 1080969471201902620) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6241755165) (lf 105565330604086) (lf 6241755165) (lf 6241755165)) (node (lf 1024123) (lf 972886381565771846) (lf 1024123) (lf 1024123))) (node (node (lf 99517413499013) (lf 1008913530458210348) (lf 8781623057767711047736) (lf 99517413499013)) (node (lf 4362543153) (lf 100066161770526) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 139652339056726) (lf 7047258149) (lf 7047258149)) (node (lf 9482770506746634698944) (lf 91268592222216) (lf 9482770506746634698944) (lf 9482770506746634698944)))))))
set_option maxRecDepth 524288 in
private def p30242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e9e009800f02d14e96007816aa74718a4032821688a7108c229433180ee115a196c331073a0cb29d0c5830b4e16fa46dc07d11b505c6289845282db05c400d816c8ebf18942fd871b0ca623ec49689250ebd4e7e0f6804d040d4e761be8d5e8ea7049c0a2474d8e622e8a35ec7530bba1d3235cc6bd0bb61ae29cdc5870fe2170a9ccc93910d7247443553978b7e16a43fd85c4a72b189c32c539384a60a829c8c61f041d204e16e881292670a84499893510e14e3e38e861b0e954e36376871083770e841cd85ab03754e2e1978384a7130c2c6ba5387824e05aa9c2c617092a1af2943c2a10f024a1a0fcc1e5007209b40fc5369a6d2410c088908ca70719c435d40cd813203329c0c7850f061ff23bac7750bca1de29bfd1cd239e1bc48e5528f83464a3c2b5537d8c8e089a984c1d126114dee1f592c48b8f071c0e88b1a8b8b171c2a785c4913f252c1cc88a7113d4de61a39377928a222e495888aa6eb18fc3dd8772a6e71dcc3b8835b0a414dc60e881dd17014dbe2d585bea6db07740e381d116214dae0ef81d117594da6085810320a54c160ef9304a6cf02640655365834e032a9b1c4b90e4d22d645a9361925e247a9afc09901e94d763dd86e2a6b707c412b802aa67f017c99f5359866e085a9abc3eb08194d5600e85f4a6a718d4225c41b08954d4620d8069089924864898920a69f014c0a3534d83de190c2fa44c1825e142c260534b89a24cd2429c08910a624bc410534991fe21fe493887ea68f195c9a2c21526871ba447d5341925a21ea836c11120d94cfe20d844b011222cc496881ea67b006c01080f4a67709541594f619ec20c1475b5339879e248a99bc93711a724ac46952778efe49da99ac4212667012421f47238bea1e1c391856a9567070c5595331835200dc05c532f87b6101a216c41908594cb649688b298d70cdc635532b83ca07e23c9c77f0f254ca6036808ca64f04340899052a163061c0bd819321614c9615986e6a647149429e53219d5e061c0b98e4100da3b4a710d31f1c4205cc70f531f830e05ec749531d8c6e197a38fc7870e3d4c6e12a83b88e3f1c7c2b5403d860a17fc01e81faa63317f42348658a62f1d143d25315824e051a069c5b107f61f22067c0cf0022034a989c7850b5a1db43e3473b8e821cec2fa531187921a343cb41b9834606e23d3c78507de16a43f787c70c7e0f442c387a70ce20532986c5a926194c3e2be868724ed4c363c287ef26170fbc3e45309838e2c62983c7cf1c1538167028dab1b4a1f3c6d44e05a60e381c3e98e04a60f1f5c3ee8e0ca60b07440ee8b7c882f16343d3414d8f061e943d3871d0c2a17d20a4c1490026053220ac1ed008e1874190820c812b105c1cd8414812702540078092a60701b4049480b80a610ea404c00d10162022980c67708f5146628c856a88b701ec22d483ba4e623a228ec92b1075116e211851d0c8a116a97fc61108714bf63098662a5f707bc1aa8224a5f31bd4311865aa5ef17fc0fc52f58a261162979c71d06b21dda17ec2fd07714bc617a835ea5df00840b552ed81522e3c0568b4aa5d7049c0b747cb8f0a1f2a974c42103da015401552e7896e15aa747c12f02dd248e12a8280921f24b4487480f901e248a746ce8f1d1a15aa972c61f00aa10f2971c8e7115d4b864978852a5bf1c743bb52dd8c764b6242cc1290771204640888588147069c05152db8846115296cc42308ad4b5e320864905694b3e21192ce9097205c4255285a50a232296ac6710dc54b4e25392bb12614b463c282270c86191c3e552cf8c92115a966c64704494b2e0f78226a59304b40b448c39186250447452c78bd61d2a962c25505714b0e211845aa583108c324845aa57f12dc276482d924e20b295ec3d10825219e43392bb9282230a484c92712114ae62c28498a56f1e0c3d352b5925e22aa46dc6490449205e40b88c890d324d443448d791de236a40ac81511ad215e45788e710ad4ace1e79296a4d3175c93488a8a5631e143e24009801200042fe842d0cb24abe455892f11f94ab60d181a701e94aae33886b4922f245c38152a9910a24ac49b52a784aa0ad2952c6390cbd19a62ec87728ccf199c2ec8668a54717942f586e2927f17642ed86e2922f24fc4a08916a543050c21a84ee9237205c48d4919878e246294fd27312611ece3c085a10d861eca94ec3cf08194a6e077812701e200aa94cc1f103e60ee294bc255050d4a5623c856aa5271e0c1eb86b10f5123c63bf88f0a52301cc07a483f926a20fa947c12f03714a3621284270ad54a2e2588502a513031c0ff8288923316043448796914b09541e983b8903b49d445248138efe0f243448703122e246440e8813118624cc3cb85430a8d23c62c0879490f3186c21f46eb90a21ba6496885a81f71ba42f186ea81f303e400c80fa9037206c43c4807900e23c42eb5287a5021eda942c91d128d4a0e1509281928e21d648e8874a4ff0a8448b886f928221ba93ec127005549ee0d181baa4f312dc27452778e061e5c48c9275926a24ca424c941109121364a488ef109949ce4a0893ea4e324fc4a3881d102e24c446487970a8f151c255526f879a1032936c25524d70f4c1415269925a23c2422c93f1282228a40cc819108902a60548ceb01562b42054c0a901622bc2933c477092d499633d83b30ad5) (ReplayFast.packedGroup 6 0x3fbc03c93f6a7cf4f9c036910702fa45829f3d3e71fdd1de62e68778889718b4251844aa83717ac3735409808a023246dc1ef11b513be3b0940910c913ae275855109dd4d660349358a82b0f3c1404227844e50547f75419831642faa0bc18b22d950560488043008a412485f81a9170d504e0bf916ca82305cc85f540f884210faa06c189217d502e9ee935306661b2c8bb40e181c24eac45b53ff8cc24fd62ed86e6a7e70eb415953f1808602429f7c21505d64d069a0885aa7cb0e7c15953d1a7ca45ca9e4c63d27f1089e9e48226a7970cd410b53a9892a11023e2c4210f89173626f84e10b9a45a218ac31d062a0ee29acc6310fc64d4e0f39352a5eb19b434852698cda49a2555c63b129b108c9d4491f897615aa449c5e70bd200aa440c34f0771209e20d834127664f743f1d3d111711f16027849508791c86249848d0ad51b2e28b816e8c0313248ba4269884618e497a4227a2de09a411393ff0bee173e31e86648b9b181c8ba437f8e420ee2113d2dd0b9e17248b5805f044e18f431b914122e64f2c19f8089104a239c43193ef0429089e8b582272796017c300833f011217348a0837f22a117368bb805f0b9a0cfc0448827114222ec9d9891f220d089e113916a86ff173c2e4882511ce218c10a828d052a45cc3828758844f4f2c02f86010bee173c2e685c9067e4cfc0448827104a228447388bb129a218c4498881089a13c41139141042a1f1432f422783de1b2c0f785f722a22aac8ba865f0dde1c1438593f127ea45cc8bc828d0d9a089c3f183330e5e0dfa555c71d27e61dda300d1710c0645a430091750bee4f2c210808109ba4fa421f90bf009e41240d48121155509a68b7935904d150264508928a80f24bc47985d6a80b1b1c708480f901e22baa01c92d1249500631d93f98c2219929acd35922c24fe49ffd141046645429fec4e306461d3a9fdc187217d4fe631e92fb27ef05ec88353ed830645b29acc24922a109a68b792dd04d14d4e31993588d974584147c357044909a6147916f04d21b2c8a047c58e0a4fbc8b947598ce21b9a365d16b0f8a18d40f3805f0836022499f8821104e209449788a111ce23cc45d8863089a4f7410a828d26a645dc3ac85d70cd61b2c8b993e18e0a18dc37353538c6a079c10a828d08364f823e2c33f27950d4e38292d484d345bc31e81ef051e183477b826922c20894330835706a61c1438591770f8a45cc8bc87ad196109a69f6916f0c7a07bc147916b00be183419f8089104a239c44093530666089c146915127ea197a131c26904c60e629fac6ef0e160bac2009178a6a745ac02f833f0112209c45088bb08364d4c6c093f386b6060488353f18e1645e42009150a7d310849f453e18c724f842f587190bae1b2c8b987050dcd4f0e9e186b2851f45bc96e828ea7df0a548a853ed833245b29f5c1e70c660d0410b428fa2e245bc8b5828f27954fa6029843ea7bb079c31a82168cdf18f497d428f80be0cfc0448827114222ec20d828f228219bc9a9d1772766441c31e891fa5f64f9a3bcc4c309be10bc8b4466f80be0cfc044882511ce209c450891511020a3c8a0866f220e1de41ab818122c11de631e873383de0892337c63d03de4bec1ad851722c2089c3ba828d0f56454433791790f7645cc33686f30c5a1b3a337c6fb08020baa147c05f067e022441288e710c6209c45088bb0836079c31a828f22ee4ecc10b9107066619ba19fc02d006a00c419f466fa2ee18d40f3841b1dee20844138825125e228447388f31176218c2268217042a13c43ac828d02da175c335866d22e618dc37386ed0e120fec2d887c6851f18d40f3805f27d2441c27d8825051e239c1998863042d13ee0448175005a00d419fd0bf22d2137c19dc4210c2210fa147c6390c6a079c20d8ef51de22084413882527ba24bc45088e70dde4544479891f117625344319353089a4f8410b821509e213ec38c871d06760cfc149828f052a1de42eb917522e61eac3378709095645e4464878d123a1ccc3f1889b077a0e629f4c6390c6a079c02f841b0a2e4f9c1ac816f25be1de43bb812722ea1eac38c90bf00620224410882727ba24bc45086ef22a223cc4a685d70cda45cc38491790f1a10143f153e7832645829f2c70922f14f8e1498214a7c3106c0f38635042e113419984f10eed4f7e14680fca7bb18d40f3841b1042209c412892f1142239c47988bb10c6113410a84f1051a1ddc2f587190dce175c33691728c63106c31884f308994f6e1fd93d98b6206e29c5c3f327154f5e007801f0c36137421f53d589be051a9e9c7750eee18fc98653d191ce218a003c8b9000e194a9e7c55b092d4f362fc8658a75b17ac37645118a22142c2b5400791ce2402000c079228201ec8b5863500e642040018001000a001c14993ad042a06b443288a11176113427884f302da0d648bb53cb832a45b29e4c11322a14f1e14a8214a78b079c31485d6a78717ac3a453c18832181c262842ea667108c99953bf80fa4b3a9dec4b70a454eee263842ea773186c26e933490f3108443c53b786824e8a9dac033005e41229d9c63109fa11329d8c8e710491166036809086cb1914038845886c70d8c1d28364819b010c08a80cca75f183c332403d83ca00f29d1c1e727454eb60f38293042a037c42f93ab924e20ca9d4c51508b1)) (q (ReplayFast.packedGroup 6 0x4ee48ba842103ce106c77a8ef111fa23ec497892d11e620ac42d88b3124a4f7410a828d05220a548b987c5089e2ea428b91770e360cf49e2875d0cd611d43d585a109561bb446485d9123a10f444d847d04c602e23e2c44517311eee0009151046a079c9ae45cd8c2e1f1210bc0e30002454411a883322d6057422f9169009210849d481e70c4e193426f843f0bb2176c30b917110c61be4883865511f624b442d93b7042a45dc14682950f7645cc38b86e682bb05748a841e384262dc20aec833275a441c000916b0c4e106c9d480e3046a4e5447d892d1166113427881e710b6085414990810b9a42fc036892900420a3407b8115209206a407f8217066605b40d688ff124e213c0ae937d0b66078c1fe8388a75b1734a0846d383ce189c20d939511f624b442d88b32842085a2e6d1512752038c0f3800122d6189c20d8833046a4e5447d892d10b622cc9ee8215089a0ccc14984f102b24204883806b25d505768b5800122c2173422f9169281a20cc8b084df10c605722e6c0e322c245ac2e6940c81c700048b58833228201bc071845f0da50bae43f82ea913b23bc44e40e3a282038c85f8833117301bc44a44fb87a64d6c14042258602052a071d141000245ac31384fb01c622e44738901282e450400093a90ca64544419806f03de000437a91730c8608941aa93ab82e6441a071c83326ea45dc03781ef000245ac313841b089a4ecc278910706aa089410f864301c645ca9d4c833000217ec2fe9175277245a29bec00122d6189c20d939511f624b4459844d09e214fa3ddc00127460ccc3dd537580de0a3a9a2c8a110c924a60f3841b10b622cc10b844d066613c40b74863808a4c522e6c5cd1066000431382390cb223ec496885b1252441c036812710c5173641980010bee17f42e652f9846a079c97c82952689241e11a89068f77079c10a828d052a45cc31f87bb275a4dd29aed0810526085443288a11206195437c91710c2e1f1408e534783ce0a5437a9346a6874d0c32b48b780921162071c28d106605b40b781ad0026022c07f80ed2102112c25188b72756038a9a9c0a101ed3fbe01f9319255e3fba966c23926a64d0c32c435b83de0d6c966516f83de0d5c3238220851f07bc14741718c8a05c2468c93511a13fbe20c85fd277520be41791689223106c4884bf180fa4b02419c83322a110be20c842e955717ec32c492983ce18a49e54913809e244a48ac07903de0d6c9be4913884200043139395279a17dc9d4917090673fbc0ca8832922313d422649078dfa196a41ac1e7278d20ce41a916d1fde241c7f78001106611b48b4916d27f6137c29e49078a2a4fda419cfef10660002430c0772585217e2fe86230dea195a41cc5fb272920d68b58fef0002119c419c24d18f920be38e861b27f90a3e323828e8f8319c49ae47ad822602223d1c8650bae228447c46d180f62aaa287c4d50ad5115e2c484e8886318ec005c42308610006000916f0c76108c005843180e2115a005cfef0002002c03d93f68017000496e916e800310c402c916b083645bc4178fef00da01bc0359107228242040f38635000218dc31c917322ee0a6425184fd06821eb2000d151105e3fbc483916f000245ac9fc916908ba45b404980ff0cca18348b893af22ea1774333843100d64204037914100da441c02c8ef71de60a4c36891730e1245e43c6800b06660e1c1c483cd0f46143c1a091768a1f0ccc3bb87730a1e1f0436e81bd02aa2fc2005c29301fe18d40f3821910be21844938913106620e40d7800b01bd1b46149863503ce106c25186d11222245449388a1116e217c41a844f0432056c0714907920e4582368c4a30cda1bcc3684907886220bc7f7806d02b920be8b5800108c245a4232916d27ce45ba3f1c92f120d1eb610c87e3089d1d8e30384c90e6d10c68b58001086245b4232845d1fde1b4e8b48693809202422eac92d105d10c620d800122de45449f480930cce225404886ef217e004c024804322d2412421886210c7a18dc31c914122e645dc0f3829502e601a4883811d03521a4c10c885d10ca24bc4508907122a24a445791710e1645e43d686cf0da617542228762915f09ac301848325e91a4e199816901da2d72218d16f0cce1bbc33293af0bee18348ba917104d6120c21888af11ce242c34886930cda1e349e853e99fde45bc000846122d24f9e30093faa7c74d0417348bb83ce4fba44ac04501211806308831c886318448b485f70c0200fc218486380d2502a412c7eb0ef316a42e144fb831245820aec17d220d002e071800b088a057218ec4df27d1089e4a08895073100068b78227000201dc84080711fde01ec883807d2282016400f93ed22a218ec119810909f62094473886327c618cc0b891768003089c8b7916b27ce0004037914100d601b4883805928264544840810b220e06bc149863503ce199c0b990bf0ef208641998341070e0e248bb831d0c7219942ee877311570fbc3f684128ef3106c42e886510be24bc4508927115622ec419844d01be13c400187790a7917362e6933522d100068b7822727ce3fbca0e914122d618d4a11800122a10cfe1e9832e800301cc8408059046604249f1885b125a207c044833f000245b29f1c1e704664f8aa11d3f71fdd50860ac844ca83f1c743b846018c22183c3009168a83b) (ReplayFast.packedGroup 6 0x122445e8898906b18bc41a53dd8c264f4618f820ca78f0c1c9e353cd80f64b729e5c60b08594f1e30481faa78b11dc33d53bb8c7619929dbc64904454abe18081fc8caf10b49578656807300e4132932aa767011c22c454d91a615329d6c61d041922c6020845f116207ea9a4c2e7269217229d5c5d925b14ea60238090a747176410553a187a64a5a9c8c0c509354e2e0358090a70f184c105537da5c223f432b48b1a5c223f49ca44c78ab216fa182c0410c16131c18288b1102207ea9b9c1a915494d8e03486351069131e263842ea6bb0184149862911754d1e0238284a633187c106415182a2003298bc3cf081a0e9c14353138c3e082a636c047040d0d8e1b48363066a31b2112c041085e07ec2618224a62318a411d8214894322241a3449b8936154c250530f8d521c4247bc2af0c864b2a227c127089e4e1a287c2af11ed136e26d850e9223019c488444b87d2103a070c06308960a5c070530b85ea0c9a980c64704454bfe12e85f4a5fb23f43294c19835e13f460c52f98086022a97bc79f0d71138e2718440a5cb178c3594d858eb6361204dc6790136097a968c3ef08254b3e1f68412a59b08c49ac49198c7e2462964c52f1bf14a86272814aa52718dc33145d58baa037a938c60d0cc149962c285bca2f30fd41dc51778c2e11028bac06d270d45ce1a7816ea2e30fec8b6c5b124f545ae2c28496a2d3010c08e5161828204c2303c607085d31ee63d8157178d45461498214a2830124883c611087942fe024908180de0242824c6390cc93fbe31b86649def0fb40da4ef5813a032a779cd3302b6343247cc8f922ca44fc11a914e9de31624594c4e71013158424c465d8b0a126432dc55b0b7d172632e85c90cb5048e2d581b6806f048c01b8097101125062718878926b01c496d492f80e223d2496c5b10379198e30687050cc524ae03082930c520852494c6412585249e30b843c924b241c333491d8e12199a48cd2a30ee1244e49f931c920f1fdc04a490387e623fe2d5927a91f323e48aa8231228923e611c824b227923de321822291eb18ec96148f38efe49c2478c64726e523be3bf930e867b18a419e48ed8c524be2473c629259923960f792d091c71e2493248af8de622ba470c41b2765237e0f292f691bb1dfc98848cb8f064c5a3d3c7a7261923262c492a08f331dfc3cc41fd83ca07f20fdc1e503f506ae0ce81aa8857106421541b1833e06c210cc1e70431113620d844c842b079c10a47b98f021ee23dac7810f69229e3bf89188f2b1dfc3ca47978efe1e5a3dbc7810f6d22464538890908f229c42348c191de23b245fc8ef1195228647788c091072284441480d91ce203245ec91d117d2216495888490cb24d44324805926a2012092c935024922ce49a88bc912f250444b48879282221a415c92f10550036496800c8baf23e42eb489d91ee175a44dc8f50bad1536470854c9133238c2a6489791ba1532432c8df0a990e6644c8398906f226c1cc4805912e0e62092c83702490036402800c901b203400648638bd61ad242dc64108a5112e031844a909f14e49d0483980d24f72198c423066120ce0f69390905f1e1c9b141f98c0a07e2260c4270981209e2129300882f1e0c20b403d848a00f2405c42110151f261f5929c8f8f1e1498547c588424bfa3e1c63d25f904c60d281308e4f1e1c393425f83e2097a3ddc7850f851ea63c287c68f4b1e143e4422383de088a110c1ef044111ee212847a841f07b4107420d83da0832104c1ed0411082e0f6820a843f07bc10f443b884210ea220c421088119ee3c4867a8f431e0c3d2475d8f061e8217fc1f305fd081e0f68206836f068c0db41bd834606f20dac1a3036919be3c187a88cd70f2c478443d884210f221cc42108710d6e03c835a89af01e4337445587ea4c4a069c78501a5085e21092e481c7163494940019dee00044198ef3042e01b422a916b01c6018c0349081228207bc26b875d22a2092c335475d9066085c036808b008a010c85f904922a21b4e08881a9156119ae8b08355043e03b415682a725920ee427dc387079a0e2226bc45522d6038c03190811066085c03680012606024408a8049008a41248b490bf0352117c5944475896e147a22ac4231066085c03684550a2a45b444a9418889f0394015428b88d23fba142c285073e0a2a10bc44f1066085c037910700ce4b3c8b5444f9066085c03792cf01c5085e8839141042e504a21fc6f10ca50d962a68399113a239210bc83300ca038c0008629042e45dc1a09151046a4e8c43288a1120620cc9d480010caa1bd41489172867b08d49a3429180e2098e32092d8842f108c289836482f319c4359415d874a0e6c9c540e382ba45b4a0c883301c600048a8823502f2441c036916b0c4e05748b6846325f245cc0228127125224b447d89070cb2196c9e69319107245e42fb86ef22e245a48ba879b0ce2108427186b50296244c27d4179800245ac0ae916d08c6038c0bc81850da6209c85f91610bf617f48bb882f22e90576419800122d6057422f9169009210849d480e30c4e3bdc7799151046a085c85f93ab04c6195437e86f922f245c430b934b087e10f426b848b0ad614442dc853e84c7454410b90bf02ba20cc000916b08be45a402493ab00da023431380e327521eec08a9049035200dc06a80ff046a))) (q (q (ReplayFast.packedGroup 6 0x39b42b48557047e2c7ca868eb300a6544e24f8f772a23120c61f550d835239b2676c9b507420ecc1438569034a155c0d392e900a2127c6768f771cda3acc241826b2a1706a45a155099e523ed49efc63d044533b62ab8569034e0694974849f07420ecc1438e63034e068c1358f6b090632dc67280fd1d19339665b855f0752088c32387cb19da1b346725341852a18bc02e82e72682085277fc29701fa393a734ceff2a1239a277fc26504d63bfa746ce8d052e0a4c7944e8d8ad2157c2ab85651cee0a547464f25834e068c07e49b5936a3ce24fcc1a5034e27e2745c229000126d674583a107660a1c0d281a7136a099c13589f91ca126d674583a107660a1c2b485571e4a127c4d989b493f3082c0f685df005526d60d281a713f227ec01549b3aa1a398a4bbc977005626d40df897892ef068c4d981bf12ed3e167c28229047e38a27c2cedf046638927bacf75048208d476f4f759df608a47904f25834e0694210802b0bc215a42ab8f749d170e841d982872a1606940d38e691e4a3a2c01581ed1dfe099411489d89eeb127421e4e8b87420ecc143950b1e4a39a40d381a30842108c7ba8f85007618d403493df1dfe0994305822926563a2c42853df8bbe082a745c6e922a208549ef8e8aaa1706940d381ef00563e642ab85690842127ca88950aa6fb09049be88deaa23155c2b48421093e099c4fd8e6308425432a87d2e111fa1952a85c5df0842542c13589fb2a1b120c7b5550b84163942a84c2671ca1541e07f92acaa0b171ca81cabb037e2ac2465c58b07aa232a350c32104111a5e34b86a10be954060b08165005553fe2108425092d53f639e87430be953ee1f985af02ce06e2253c4a711b3205c46c54f987ca1b3494354f787e6058c0da547fa41240a4230921aa66f15e43988799266e133a954c67308f5133e258852b099d06c61f381b086234aa418842bb8b5a1ea215bc2bb074e0ada46ec57128fe2372a7ac6a5092d53ce2588896a9e31b74a7854bf8d120b6ca5f54f187f21e92a77c5870b521f9c2e154dd8b0e5372941c6cd25061ee2a76c7cd012953ae1f7840ca9d30f4495b54e787a21fd4209415b8b4a0f9c3ad815aa9cb01d410f4273858a094c34580b104e5234e4698936a9c70f9c2d287b6a9c30fbc3f4841091e71b0c4799496a9bf186410554d18b021a243e794d10f2d212e1f186c70b4611cc06e884aa993037440dc2a1103612aaa2cc3c728b21cc4423893d299153763fa92b6a9b715f43cb54d984360e1aa42c2c5290921361e6945e82b7056c3dc81b1909a06c2a6bc7ef0ef1535630c8208a9a7161441254538b06514aa68c253126224e4437886b12360a741388701845e1c02a67c81903555336104861d0c3219baa65c253058a09caa64c68d0afa1e62a63d273292d53162be88dca9871cc4a51448988e61222a5fc7d7297d53062d385c2a97f0f7436185a1122d234e46984cea97b1a8ca5dc6990be90dde1bb932ea92f1684a4b4795878a1cc43ca547da8fa302aa5cd44f0a0552061eb9480a96f16142df54b1818252c2a5ac5a307ce525aa59c6c50f6d52c605d802aa95f03143589488a95b185ca074407880e20743cb544b8ac21272242d44b090952ae0628120a95311cc24254a78fd61712a52c5a90fce1702a51c3c5061e1e52a40c5872901528603a82b8a93f031424e549d897604c2a4dc22d2315526610d80eb056552063f89480a92f1b0c3db5495850218641065493879e506aa48c3ef079e1fa4209548f879e517aa46c4b70a410d161098344a91711cc25554898cb61272a43c075005552163628916a90701ac07e54818d4e4adaa3fc93b118216daa3ec1bf170d51ee08e8121050251e603593a8a8ef1aa4062828686470c8c35e4917922e1eda9ccd39904e1227e3c0875b05e2227aa3ac3d128bd515e1fb9456a8e7191422954718fea383aa37c5a128db11cca32546b8d9a1edaa34c75b1bf1212e42584aaa8cf178c32f430fa5520c3aa32c7b7250a12aaa31c32f075a0a0aa0dc3ef0fde104a9e9d3d30c7e506aa30c68d1769227e44f87b8a8bf0fac209545d87d60ae2269c4d30ad5516e3ad87b4844f0bc411354538b4e514aa2cc3c10aee02c409f81aaa8af03b447f54558b061702a28c48928a206aaa29c5390b81233607682b89097212c0d8481b90362332a28c8bd1085513e46b8948a89b1914005544b914224eaa24c61d0411511e23d856aa88b24e445e8488a8872ecca20c1bf185550fe14082590d6550f627484e52877014c493543987d20e04937543787ce06c43da814f0eaa0d82a1ac68d20f150ce3098208a86301ec96d542f8c1600e2a16c6132857011c1055429847a00e29e3c041278e215c9e0527d80e649f21b2c4b106c9214e01c810f10a523de03a88f6a84f16bc0dc542591ee0abc0b380fc906f0a8443a8836a84716a43d4542180ee098a303c4c90c0d226640b88988a1f01d4287541d8c521962a0cc5e52835505e026820aa7db187c9f653dd80a24f72112c60b0449504e2d7927aa5f701e497d541180a21874192820ca81b013c21d451b8a364b0aa05c5ff00714ff630f80550881209e04e8826a7f721fc17346798cf2097a9fbc5eb0bb61d3a9f7c5ff0c461bd49be8038a583145496053ed80aa503a286c50d0a0e15aa9f4c4df101525060298940a7cf) (ReplayFast.packedGroup 6 0x11475581a9163d2a9637782e704c2099400089f9808e27e202dcf3907660ea40d381a31c6e38ec7bd8b3d1cda3e7402d82b51e3a03f414a811b1d0e128c56c405b80b63e5431e8e6d07660ea41118aa5057139be26b828f1d9a23847d24e6d801a016c734d2931f29396e76581751d4d394614086b89c8f08cc78e4e37a5ba016c7ca4e33856a3c9270dc63d0cc1339e1ff84051ec92ad61d083a90819274696386b492ab1834a3386b6881f26940e289d08803103c2008a3882a338dc22f8e3280b738ec1d083b3034e06946628ced25d20a046738f39034611bc1268467167a3e4473193b500023dec0f2826528165084494885102363a1c28a8955156a025c02d81511d99339e66281a5034e339c9748ced9c7611b47b54ce7998a3ce471d81a5034e11bc126846d08ce2cf47b58f911cc63e740008f7b08421bd4132940b10aa21fc17382951e3a07bc960802b1d9a014c0ba8eaa99cb543ca054cc5834651f25eec5eb0d752cf60878e62954b0484956433d80d20cf2070c097020a128c07049f78482502a226c05f089926d6338934c936708bc77146598c4a1962471c1ff0501224e12782471e5e4f4477148838a4a13f453c4853834a069c449482185323c32350c5e30d7507e6006818d8c1a199209ac1a5034605aa006cf391f320e841d98287136a003471d813504d60124022818d1c8e3a8c0d48b1f045208f412081731e2a3d2c7b984d71d8d06362ab85690092127c13589f6826b15a42ab81f91c310036731800d021e09ac04089b507420ecc14385690aae127409a89b31f2a015437c824d00020794a05885110aa21fc173828d1e4a046c743805b154904d62b48557093a043c135808107420ecc143812115990036135818d136a00b41d083b3050e15a42ab83af0d4207d40f28605047e00e442888e3093a208420d805f10a611847b58fa100a60cbc755830b167a33140538135001920862b48557093a08fc302803910a20794087826b01020e841d9828711062a94410811a954b00b45668aa512aa26cc0538053001a04d4755488380b6220a4fbc48319d5238e471826b07420ecc14385690aae1274675490b9ef611947c848e39366014c23e87c509ba3aac0c78f9091073a1c410d4211ef51a860c680010c6e184c332418d936a005400b83a107660a1c2b4855f0752155c1d7856511c6339415a818d104208fc12682491216220c7818fb50d423d6a485c3af0aca39447338e5b0d43184c31e828f0d41220e2ab8569136a157c2b288e307660ea467282b5031a208411f824d049233b424f802d002a005c1d0828704d6043c48589f7136609ac56688831dd63d9c30993ba910709ac0d18bdd16861bcc457890d1106386a4fbcefb1ee60144241950b1d5d242e4fb8f730c0622bc241846112164b8c21649f78c5a106c135866d0c7a339c7738f4b0c26180c45784830bea24144fb8719100d339e31e83af0aca135c1478ce70c261a862fa86a10e4d339e2af84430aca14947758ebb1e12120c27e8ce699db01546764821904238ea70dc28d01fe070c174482187420ecc14389b50ad2155c0fcc1a30092011c24f8e6913662d0c0df8bdc831b0ecc1d48ce505720a344da83a1050e069c0d1818d104200b470d86f303f2386402480471cba39a4728860305ce4cac72ad2e110f907e6379826b05ce21f43f192e1115e07e4723ce4700aa01247124e479c66011c7754e1b8ad2155c7368e4704d60124a89418d87660ea467282b5051a26d4016818d1cd2386c302932b10aa21fc72a82e70de63e7272ac3b30752541c15c418d87660ea467282b5057226d41d082870ad206942ab81a703464ba424f818d104303fc07a418d80a2069c0d292e9051a00b40d18e551d061bcc4108e6f04d60b9c43e87e3115e3a8c0ba818d1d8e3d2c73ac355274d39be72e84611ce9208637981a7034a4ba4044882110464ad443f8e6e9d0739b47bb826b2a2139560d381a525d23952737c2e704d6397430189b30859395602f8e751cde39547c44e759caa3982737c6f304d60b9c43e87e3115e3d9c72ac6490661386e7348e511e06043c37982e710fa1f8c4578eeb19db014c74a81a5034606340ba8ee71d760d540b44ce599da339470d8e5507420ecc14389b51d6639a40d381a3186a0a5c07e8e749cab38947c2824d044618f477d4e1b99ca33b470d8f85047e0904111863d1c81386e72a8ce507420ecc14389b519da3acc3798e69034e068c0fc885510fe543473780fd1c3539be72a83a107660a1c4da8ced1d6639a437981f910aa242443f950d115e33940d381a31cde03f47414e6f821e39a44da8053034e068c07e83a107660a1c737811726e5395667283a107660a1c4da8ced1d6639a47288e19047e0e841d98287034e068c77f8c3499cb0e841d98287136a33b47598e6919ca3944a8482410452399c9ef8e54aa13181402486f30cda00b4a8a932a99cb155c2b489b50092127c1d083b3050e33b475986f30cda39a467295090c0a07e4a8ac855121226cc348550d852e04141735509809254447754ce5809254247758483196e0a546728edeaa13012412082292a12120c7b993df1e2954261148605008a1bcc336802d16861a44486881119ca07f409c8e989d6739a42b485571cda3c0c7598e470092127c7bb8483187e090411495089d67)) (q (ReplayFast.packedGroup 6 0x46c039931e9047068c07c8ad91d0e128c7bd481f90424f340bd8ecc8f830ecc1d493248e4f007c9aa42eb885a215c99540899e72003c41083b307521f0431e872701120ae411140899f32208467687c11c8e003c03f81a703464ab407e80ff051a279c38586ef005a3dec02f881f0112339c1758822903f017c007800d009600b426b8ac3103e4cb47374ac38112017c72d49e78c7a49c47cc472790421f0431e800f001a005c7cc860d0ce21c14393934c8f832b0c676800f001a005400b8f991042183403f87c1001e00340278f151e3211840168f291c6618b473b810913cd2b0e676800f001a005400b8f991042183403f8e471cfe1f0633887050c6e17d4393cac30ce2005400b83a10aae1b8c3e087269cff0844016800f1c663a1c02e82110212022440f8e7b8dd23c0a723c00f001a013c70ccf6b08c23dea676c00f25ba2082561c6b3018e1ad2553c13d02762a9a410c0811f32208466285cd19da3e52449c1ed009a00aa410c00d1042224c7bd8e4701d63864089807f1585391e41080811da11c9e2af83a9075e1594393879b0f5138662338f949043020441049e789464cfa449c081001a01dc410c07f02363862110cf1d05263a1a03fcf9900fe2084110824d1f29088603f88211c9e224c769800d00f20882449c8931e7e091c7714893849a08fc77d4821936638ea110c07f1d863cfc1238ee30c323b4c006800f112605d474d407fa52626cc71d807f04423d141248f5a844326cc76f8ed31c7601fc00689e700fa391c03a882109460882723cf3504923d3a410ce7f049239ea110cedf1da600344d98e3b00fe279c03a811302362bda03fc07f136638ec9498ed71c8d01fe03f89b31dbe3b4c71d800d00f201ec03992931dd620841108f3504663c62410ce7b046639da110c00d00e60ea403c83b30566044c25182211d1a2082110c11715b101fe76f8ed3001a26cc1d983a90346088431d863d0c6e01fc15a8eb293cf3bcc4f38f0c9de708cc11b8f2e84433b7c769800d001e4e1c306820d003e26cc71d83a9075e3bcc1b08e4707660ea403a822125260ae2779c1ed0c1a0ebc2b283210e4e52ec3304ed3809a3b4a76fc9b31c763b7c0004ea38c1a3a8a76fc23f1e713b5e1d983a922de52841474e579f0a3c34771822d1c5938960298e56901f3b5c7128e408233012c08c4763901e1d8a76bced71e4208b477d4ed78476091c76f4e259c5208bc71249b39f0601bc4d98f1d1ea608c479c4ed38c3209f41054ea79d4e070c0e7899a9d4f3a9c4c34ec783463b1a765c04308b127264dd897103b62722763cec71376075c4b84ec7838207344c34ebb822a0032749c29909463bcc5f449b387660ea42ab856513663e0c035806f00e201b41598ebf1d8639c4765823504520a4c7698ebb252650b49ee84151dae3e247498edb09da128c7638d31899234c27c1d3f1001926ce4d98f75801e010c00641f9834a069c0fc49b39f06053c1d083a9075e024403789b30c1a412433383670e16104c1c449b39eea3cfc4d98f0c9f0718647c1820a9f4318fc3734f89a2821aa43334f8384fa0ecc1d0947b01253dfe1d983a1034e032c067804d05053dde02580d09ee70ecc1d081a700860a0c0684f6f8ad2155c0d380cf0192013c24b4f6580f20d5410f4f4b90a64b62792cc05162b2ddc0e48b14980b074c0df8c049e23003c07e4f0980ea03f255ccab9037e2aba781cf391f3a20d478e4eff8b020f2c3cb4eeb9e8a08cc7944ed183463ace09080f89cdb34740ea8b50978f31e462a80dd178d39a60df89b89ccf01f49db40a981522ac2723ce471e71398629881571da139760e18ac09caf06949ea4e4f9c9e3c341268f209c9f08cc11d8f3e9c33044c5624ce58c523392552c9f713f3395417349e784923c423e0c7c10299278614a93e31069276e0a88e40822700340898e57021a040c716806b1cf5044e0898111021638640358e4e92bb068c4a88953038625724bbce5d1cce117c730405b92ee016c22f84691efd25de7b38f7308c63dba02dc05b1f0507e62ef85e10055016e22e8faa801b00340fc8e6900b625dc0f78e6d1ed607e43218f39001a06942af85570aca069c4ed8619008e083401584231ef6117c4f0824b1ea60a3c97d8415063e3e9476685251f423aac27684fd099237c24edce631e7225dc0fc850f1d0e04143218223051a016c0f78e6d1ed6003433885690aae12641d983a10aca0a044f38001048227dc4ed8c3f10aa011443f8c3d154a10a435b8c430c2a13b20fcc1f90ad2155c02d897703de39b424c8f39076606941d081a713f2398c7ce8f950dea3acc21193b700560a340238281000209044fb8b1f187e215405593fa9d6707e47ca805b12ee07bc7368f6b03463dec22f947c93f309844fc89e79cc6099400049b192ea26c40e289e69d4f07145184ea38e1619820fcc9770c7a07e274ac13d266d3a0e33893e09cdb06940d38421009200aa71bc1a312e606fc4d74e3387660ea47194b3d933606fc4e449779e3a398c02d8f39034a155c2b281a712ee08d411482311f2a00047a981ed25d2011c9ee841500563dac7558fa109da13240d4899292ef016c0d281a7034625dc0f68047005625d40df89b092ef398c02d8f39076606941d081a703460a040008265167a25da4edc1a5034e27644ed802a967b) (ReplayFast.packedGroup 6 0x15aaa0bd425282e0c9aa12c3270c3a0caaa05c07b02dd3ace17a8eb29e8b0ca430c8f44a507168494153fb9e720ee29fac045028d4fbe2c686a50cdd140e0398168895712ac2a5850285430f9436282a0a7c7162424b53e18b5e059c0de526f87da49ba9eac3df07ca362a9e5c24523153f9e7fe8fe7048a400a137c25310d609ba989c5b12519455631b93129fd33fa48aa949b20193fa67f4823b048e44f29e1c5a128c94eee035806f05650c661d68319050541fe3c189df01a616c431f907ea12342446d353b78c7e1492808d011232a08b48af533f87a60c4c99f4fe99fd208bc7fd53b58bce17b437152c187a607fc9605373802e00a40a3535d84920934119919aa6ab0f84a63534388be408299fc277077102260448280a66f06e4039927a9c874cac718824b1c854cae7178f31049e3d02992c06d02d14c7e98e8661262718e43e55311875a0a0297fc6390ee54ba631c87770bba19826f1c6cd1bc54b8e3638de8a58f01b40b752c180860a02945c2b90566190c8b9c06f0e6545be2ce8e60a2db14ac945439782b21d6c1a4416582ca06da14dc29b072e0d0a761cec31c1123962d883fb11c945463b687caa1230df46514e7b87a639ec19350858d520a1283fd28d02993f2635284169f6b1684a354fab83e62b6a7d2c6dd01a53e7624191e89f131e2412c83b8914b1a24129827081e3069417b88a481df03c40774f858a2e14ea7c1c71b0ec53dee03c82229eeb37dc2958df29ed7027c77d4f67aa0206e27adc67105052396472807522d93d3e2ec93f49e530eb41cf83b31e5103be077802a9e9706e4947816e8ec71d8c01f4f4586520cac028820a9e7f15f42c08b8a95b70bdc015476b80de2b6a3b3c76b0ecd3c7615a8f1d05713ce623b847904bd3cd62ab85691ede1272794d29925fe0ee2790c04d270d3c661ed8f18851f01d41474f1d80ea1cca786cd4b1e1a328a78cc3d91a253c5617c83b89e1b084c6c34f039cf60cba768c3d31da13bee0dc927b00e603da779c04f08813bae010816e9dc73e844ef4edf813e097a76bc1ff05093b461418ecd86260ee2761c7dd1c053afe2d883fb0f953aee37085f48ecf1d9c2fa4eb387e60ee274ac2590cf53a361fb82bc9d0f158424b4e7f8d0e536a73dc3ad05111b5e36b86db0be939de1f294848697117c1a54e7180f25092737c587295d22c630588b09cc708d49ae4e6187ca52ca21fc623087d1f060e387c09cb717ec32c490b92163e5234fc3c51d29054634f81509c8f09049f74e37825a45ca0d0c06122a104960d0812498f7169463d4bc787c22f1a719c04127951e562bc87948c0f0f44a70403f807e181a28dc6410a3524ae2c394a491c308d44954171884605c2033c06711c123fe1f688fe89c7186c2714ced80aa4c4a673c3d129b920ce02a8832998b085c2e6828098f70f9c3da4bc78b3a516a56dc06b056d2b5e40180d295870e9c1cd8282956f1fcc95e49e78b561fdc2e149df8b620fec3d449dda4f651f2496c2b505720264a4344918d520a1a226c3fb12590e4624584910ad50d2e31385fd272a00d447e88fb256a4cb4217852b08990d261a5839106911b3e33686ce894f166c25884a70a0117e602e9310844b4ad4970822489c7014c271443f8bf210fa4d8c06d25d525764ae89b1049a08ec84249b1a12208cc845495d9f8e3f2411a8fcc912741fc842822d1f91215e0ab815917fd214e0d281a71125208630a93c28f8306fc0e58aae8d3f119c2368f668abf003c96c4215a7ae4b62040d3430429016e03980fc806f020471d805b006e08860358eba82372c840df8bc0806f00dc7c88f99006e046c34f806f00da01c42af8565006e14841d483b3056601fc7bd82211d9a13d462c469f9eea003442985cd25b23dec7b5845d1f21046e01b807f0abe155c08d85bf1eea06940d381a31c6e26c4015411b8766157c1d48565034601c4037806d0566148462a8c7b0d3e3b0a02dc03700b6003408983a900de0ecc03582b30442046a34fcebf052639c208dc0710abe1594036852103462b5c56d8e61156d016e7ba80371f32069c06488570b9a098408d885300b201c403780010d3e016c31b88208d3f069c064826126ca11f403f82eb1ed5046e7cc8f750b9a046c04642eb8c160baa08dcf7526ca3e640d380c90d3e098408d805900de01ac3e0882090473b1c4ae4037904600dc0388f751e95198e06286b2806f020471d86631f32068c01b800d0b9a51f4485cf7b08be3daa01bcf7b00d63a1c03f86631e720ea403783b300d60acc036805903462f1c20d807f1f32117c7b58f1d1d9a185c99a85cd03ce24ac26f8e6310ba00dc75546638cc63e5242bc1a704fa0322175c04105d508861108f389047020471d46638cc6199a410c07f1f32069c064827d00023dac40f8e7b10a1207e020860b2655198e33186390c7a3e64382870b010201fc40f8e3b0abe155c2b2806d0a4a170c29f481f9e7238cc1d983a9056a003471d8e8d008606940d389dd13be00aa331c18d1f31046e0d380c901131aa406540819f320ecc0d283a9034e020441080891e72331440f885703de18f43318f9d1c3210842e6802b022601d415c811b10460a5c74348579f3220849498cc5103e242c78e8f391f3a0a547cc8cc5103e3e741d983a9056a20840408e190b9a180400681131046)))) (q (q (q (ReplayFast.packedGroup 6 0x4362accd4570dcd565e2c4849eab2b1624272559380de088aa70c01b29c156460628284aae30f34ab88410ab1f1a2c6264f6787da3d9aac6c7f50f4149e62c1853924f1549e1789526ab1715d455855898d4a1f943ae558787a21fcc7e453c58c76114a3a0c69b27891aae35587410cdd234e3ca873111a5561603a93de9bb7165c6ed4f3f8ae63cfa7dac3e51f69146e03d851aab070ecc01b867d07420a1aa43c033000123ce3e788f2a86f1694a1b492da90e24b244fc3e1113d0d8e0a78362889f01cc2275581848208a48d355638396075458450a78a2a55e2847c42303de558a844c1d5163537c62978cfa85b30b6484490a7052a423a16cc2d91be24622abfc019001e0342abed00b045a461aabdc4df27c5042626e832a820b040408481051f8555e603d92c28193006400780c89de719242fa4495892a3bcaabbc247045a469a02ac055087555d62b0855309d155ce1ea866eaae30e941cd8328aadf04ac0a3556b845208fc7ff532b83da55aa721ce432655451687681a920d12a862d98aa0a02f12ec8a2473f83aa254217cc2f90e7d3d6623692069d67068c7594e439c8609241268f58859b405c166556d8ee61492ab5c1f1050555a630c86baaacf4fb424d55658cfa00daab1c6490d2d5586133826520d5202e10b84391016186c1965463a01608dc8c3535d8c1e184c194518b8eb6368a56dd3fd0651015602a8ada95431f042d9936b03aa2a8218cc3d3063145e619b8c70a2cb3c543a45017a6ba405c11a824b1ff9405e9ae90030462405a5eec5dd17b920be18f882ea2c3030c015482f842e20ba8a2c2f722c11a862ec86a0a0ab07140e78b80905f0c84276473f8e7e20ba29bc52f0a6e36f226ccced09ce0c9427244d389b2134a81acebf07f6116c0dc4f9d9f3a47ca806c0d10241400690c923908ce409a7fdc3d328c53f9e0e581e103aa2c42781c61708713bce30b8ef29d9b0e941cd832e978301141974abd957a2f02629c0710e4d0c6e18d8ecc849f1e1417a91788487090c1278c53045e091c7f3424f8486093c11c8fe698a73fac11d913e8487314c781822b04863f9a781d19b045a405a629d165228a08dc7f94c3b9876314c11782472001314e7f8823b228530ee8bd9035045a46c2554c5b303c24c140ea8aa895b70f4c02780531e052b561d6839f065d0b3616691852316093c7fd42cd859a403411c9008859b08ec11b91c085870b341614acba5322b6c1dc42d580e2047a161c2d515960b0c61d42d5996a314c16a8ad485b30a5c14991b2859b0b3416c4df1853247625edc5e50bb21d225e0cbc517ca0afc5ed4ac1a0aa09b48a94abf8a66367a161c2bf05862b0255ecabd17820b045df4abd858e0b4c5eb42df8a5e14cc6f842d9957a2b241698abe859b0b6416682df186943762978da29dd700647754abd85820b1c55e4acb85920afc565441787f6105a82ed05d03524372aafc1bf17590a7615f82530539534636283c729a1557667694d5273e126aaadc1bf17bd5526730929f1cfd4dde94f8796869b0ee41a682b28dc31b843bb53278c3a1d2a079d54901e617d2419c833041e186424b50cba64e3f0c088900aa177416c08690128cf3004433c47b98022003c07a4727808e022a079c727004a03ca392d0cb21ba08bc85d441783461e1494c841685ff1c9417f434587c21d6c3dc9377068955661f48412a8db1684361946c903b20749974f678b5e3d9aaabc22f205155561f087b8974304e45d0555185324652187c30f2aa11c8e3228722aa6f1764a9b555384a60f044025551878a1e62181d2750f2621a4402830304e115262a48796aa9f4aac3389534aa9b24fc0bc554b87ae0ee2aa4c023003a03caaa3c021003603daaa2c3ef2a61550e1b78346844f0f7c113552f9b4e54bc6c3537987c21ee43ad815926f155061fb85e90bde1b8ca4347398e72361aa9fc5e90bde1b8aa51c7310af204f4a514ddb8b3a16846ed553d86de0c323dcc59d0f712e8609e8ba0aa770f1473f55398e5a501aa9bc5db0dd9381e07d91e69bc7378c7038d4e9bc7378c6a48d358d8634d26f1c6c51bc554d62ec86e4aa4f0564a93553387da54c61e78412aa5f0dac6b8515187ea4542a96c63b0be9381e9718e06a7c30fcc9f0552b87da2ada1ccc8850731027e155809eaa530e7c206552787c21d6c9bc8bc6aa4b0dbc6c349d18c2a2742a91c2fb0771548612a92972a3f0a0ca8ec04d0547184c106429f85460e4c14f54c38b0204fca61551b808a0512a8cc5d90e95545e1f09496aa2b04b417f531980aa4c62a89c60f0e95544614382832a1b01349d6550b8fca3e92a84cd871d77382c39cc75b1bed1cd61f58ab68b971ce42e587348dbf1b7c75d55078ce2190c37154e1801e051aa6ec3d51e8a19baa6dd31528494d7e15c82b500ea4d7aa63c025002e0322a5dc3d50e8a162c33754b38092126aa57c3cd26ad5296309860f065917ae2f585e30eed528630a86b4a93701e415b548783e207bc15a5485a386453c136904ea84b0c9ca12820a8f731d6c3dc547b8bc61ad20b1c16302be00aaa35d46700f20aca78ac7871e29519e15c82b30c861cca761cec31b4d4b9e2c492e68cf3003c07b409f813e19e283fd4671c110406805908d0202414a20bc58d082e1a6c83f54679c161f4c6d35465896e1734276545b897e) (ReplayFast.packedGroup 6 0x174e72d871b0c4a23ec2e98c3f13ae1a0440345d38d061a344f18806885b3e8c7b685550f06158c7c984e5098a3204621868d193110063c387852b850a3e2fe803f0ec64ad42e992fc81c33cec37c8652800f10b47b680e11f2e0a3c7d18401000d18b67aa854d84963cea200c0611da6186479d824d049608d471e8f551e3e011c9ba851d0c9e3e9c3938eac800f3e6c0708f97000e3e7c378866d085a3db41478fa30bfa189c20d80611e761c44126824b046a38f47aa8f1f26ea3e9c38d8a87087d001e7cd842d1eda03847cb85fd0c4e018479d824d049608d437c8e3d1eaa3c7c9ba86431f4e4bec0038ece851f3cec126824b1c7a10547aa40e1885a184c79d80e1264e3d5411885cf1e3d03860308ae90c2615347268f9f1e763b4c73280e11d121e243c186b30e16110c3c3855d0ac607b4316863d0bea100414784d71f4e220c76744019f523cec1d183ab080118b67d18ae90c2615347268f9f1e763db42168061076a0eac2aa85631e3e0ad414a82311eaa4f7475684ed099234922a6c6131eda10b457480610f120ed43c383ab0aaa158c0f68f9b1ce63e7c316866d1cf217d431c863d1f4e3c7c3ab8e651e760ad414a8233046238f47aa854d082a4f747448fa31d5a13b42518d308eaf079c301841b0f0a120c01d88a9265a201c9a887571bad39e600b93871ce63db421683b5074615542b182871cf23d549ee950d1d5a13b47d184c914dd39e679d801f076a0eac12482311c7a3c7c2a682b927bd39ce7cd86130f120ed43c383a3075607b431b85f5002e4e1c73987091e760a1c7d48e79080310047aa4e799eda15543c1856327ba543475684ed1f4613243c68a729ce71e2431b87850dc539363c487830e0a1aca724c789076a0eac3c286e301f6190c1594e458c861bb22a6c06b0a9938fe08a92f88e4f0c047c1454d822a1c9a216c06118f900ee01d842c899f12c42a684ce9c3b3874789824b1e1d387611c82351e61019e3c387850c8e0d5c3b94007800e019a11bc35f046e31aa28ec05127a1066e28e819a950f23f45439406857b0a5462a406180c2387410b82bd1c4738f42308f6c857b0af47be4e1d80c20af457493ed1572137c71e8d11830e3ab2574c5670aaa1264769849695733df471e84651f2512462b38555092233b424c4491876a0e8c2484aafa6d62a8455c482fa60a2aa457481d3155d13f671e84671ef901860309319008e0a8c15e8363ab563e5a030c2bd1efa4ea404980ff057a13f4ad586c900da01bc035801f0f121e1c2ae85550ac607b47cb942d0c2609842fa806106c61bbc70e882f1a2138762ec904926453446ad58e1c89fb4ea415e8ced0c3e563410b809306c709841da806b00de01b41d180ff28ee3df4030c3ab076a0acc3c280fb00c23b3c2ae83ab076a0acc3c280fb037a0ec42b183631e8239f47878f470c720d9c2928e9286c73c7c2ae83ab037a3a243c280fb1f3e0a4c2ae856309462fa40ab8d331f2e412429240619e763a2478f80611f3d0ce61d583b106ce15740de83391d823b647628e730526128c1188c5686730ce473c8e8106c63a4219cce231e263cb479584fd06720a5c6884e239d263d747df8363846213f41b14e1d9f2e3cec7aa8f1f2b4e18dc11889e11f3d1b267b68f9308ba3df2327c3b50746081c1068619050d0af615e95c71c790af6ae482bd08de193c364824d047638749df8f169c3b07b430f8ef31e1d1b260f68f6d0c3e563477986411e3e3e7cac686210d921954686c6f51e751b2602e88fb0dd21b223d1c66d0de21a42364c4432b79193e15e84230f12159c1db855d0aaa07b42fb864f1de61c8c78f8f6d07560ec498c93ed2b520c8426e835f1eae45e47d842bd88461e241da85670f0e0edc2ae83ab0aaa1e141d881ed083257242fe846d1c7e3bcc39185f50c421904722805900f601dc03884511c460d9c15e8e1d1c56393472483410532079c6888d0d1a2e086436487570f453916ae4846d275238f2030c6f5046a01844f04e3fab9211a4236861d0c3217642fe841906624eac02c807b00fa01c47118e2b1c7e39147258e1d0c5256ec724866d0532175cae28e4c8baf079c38d83410bae4d1410c55cb852e32faae4d2a11f2d571e03893a8a54307b4309952c8ef71e1c3c286450ef525362aa8563024e25349504ef38f121e1c2118ef28213137c08455c58f0e1e1432295c38a261dc2ae0c6f50ca956fe02e95bd9e76238441a8f9f1efa508474455a38f121e14ad153278f0e1e0c1909326ab771e241da83ab0f0a1904a1082b30dd9169637989e0836316940d855b98a2e1dc2a96c7890f0e108ca9655b78c3e1e1c3c195b6885b120c21655b789ba1d223bdc5130ef556d619b83411d8956ce1d183ab0f061e1420687faa5ff1e1c3c292feab6313843a455af8c3e0c727f3cfe72abf557c61355ad8a2a50c2ad5cf7d08be3db2ad4c5fb1f45569e78f80691ef956962df9380ab47190437655a18bb21dc2ac6c7890f0e07b4210861f0be91bae31a822903421bac40f504b87a25632047c06f011d2c0e030823505260202579c26720952bbe5798b030d1a2bba579c68b0d122bca404c589101213b2040c629010104660228118a5370fdc0dc929b24f5567e0dc947cab3b16ac1f681b8aa1b0c84a86559b80da22529a8c63526a147de00091f70616)) (q (ReplayFast.packedGroup 6 0x1e0c21284270c591c8e012801f01ea1c8c53489c30d8a0734507948f14551d7e00f801726ca0032391c6c30d8e1c8c9bd8a188e6f009400f80f5135a26444b8873712a11d5e9b489668e6f1b0c06c909e8e571f3c7de4727800a3c047d98fbb1cd6391c7a1462d834618b2391c96f147a10942138823039a15ac2d589d48d231f3c54e468f8d1e29543468a028d1f1a1c34489fa8a9b15345234683848208a48d846538b4e1482327c3ed28250b9613282e5285d17261f5933a8a9b1724211854d0c9e1174234921a8c9f108c210920308c64822323c267103d18c613386ea8c5b16ac2b54609881e2cf2172ce5505c917ee08a82848b93108c90c85e70bbe19942e445d1879e22aa2e4c4210b91172e13290708b93481c22f92388a9b179c2ef86648a3b258c4b5868912ad12462ca8990890b0fdc93d44818b0a53fa0f5c46d268507a60f481eb100911fe2c084851dfd10fe2dd85b9251910be1fd87ed085b0f34209442b8f0a16a494644018bb2178c35b41a18342174434843b7827a04e4596436598c204ec591433d87921a242b98796866f1c441428ce08073182413289f900710a3e11b8bd283cf09040f34239842e031467642378ca230aa0d7c237035e426c84c8463212d08de893911d08c64492101c095081a0f443fc41e7832209148df4191a3e208f48e540e19d4e272203ec6712a6a1aca030cca31c0619446e0403b808210ba018c587209500162b1855d0f0e1e240308005084233b430f958d00763e4c0188f5501c2130c9fe8f3b03223e5c12581e70c924d343238f7d1f3e4c3c7d3851f0dea01f20f3c1e72666066471e41e79e3e092c7be95a726b223b47d3863f1f3d06460028f3b00623d5401d8f932b1a018495086390c7a3df47d392cd1e3d03860188f5500763e4c002958d0aba0eac1d8856301c23e5c95086390c7a147c1af818503223b3c0cc8ead136238f2070c0311eaa00ec7c980e12822064475640e180623d54002958d0c4201847d180e10a9a2aaa070c061000a563498c830100763e4c7d185fb01c23e7c47e93610e6e1c6c7d386450c8e3df478f833d1e75038632086430c7e3df4ad380e11f4d017e4888ec48077017c01d8fa280bf56dc002403b8062001498c83a307621ca4ad7832a80630014ac686212632187c21080610f121e1c190803b269a079c7d18f9f0bf600c468686528063001498c83211f46079cac6803b0c8e3e9c2fd871b0c923df430f851d1d5a0c0403088fd12024d849d8873709864cd471e8f3b049a00c402f87ac83cf0014ac6803b0c7a3e5a01dc0052b1a33b403083b5074615741d581e71f2e18dc15a82170cce1244a3b803a83cf079c0028fa726320c847d1871b1e3e3cec18080610bf608d4a0e88fd26c21cdc26193ec83cf001498c8321000a563431f86390c8a018479d8f7d1f463c7c7cb8f9f0bf60cf2070c71b0c6222d439b40bf8aba1554ad2403b817e00ea040c05d0466169203ec4f3193900fe3fb853e80773beca3e40099ea20eac1d886390c7a3e3c11b8f1a800f08ec02e8080800b001c0308789076a1e1c1d5878303da2ba47be842325423e5c14780051f36186435994bd1de63cec3208f1f056a3e7c11a82bc800b0a3c1308f6d000e3df49508f970bfa106421180610f12159c1db855d0aaa07b433e82391f4600ec7aa80051f3e19b43788623087e23f447d87e30d1e3cec388824b13d2201c38d872d1f4e31941008722800b001c7be92a11f2e18b414781ed0f0e1e240038f7d084619042fa820304024a847cb803b1eaa153411c826100c2172447e88fb1e7600143148f1f1cce143c1468e8902164d22002cfa31eda4ad401f8ead1f2e17f420c85550f06158c00484011f2613949e084c5000a10ac64c8c610d0254e2004cf551f2e3e8c7b685fd08321e0c7d3871b00fa236c78f81e711ce0cdc40380090d0231ca03ec3ab07620d7c1b0807d129900ee0038f7d25423e5c11c8fa3051e09847b685fd1c2e01843be803b1e3e236c03e833306ae3e9c38d862501c23e7c79d86f90ca623eca01876109e224a2070c6250e3617f420c866d0de210fc3af88fd11f61ec43d787e3256a501ca0187a30d1e07a400281eb0ec211fc240879106ca10ba01dc0071efa4a847cb82391f4619f414782611eda17f420c80610aaa158c0f38629085a080c2e5803b1f3e19b4378843f11fa1f8ca03868f0e361cac7d395c50e2213946fa403b84c24a847cb85fd084601842ae81ed01c223f495a803b1cca3cec37c823516063a2403b80992b4600ac94d828d267a03fc9a440e18c520382316c6f91e75172e21692a11f2e18a42fe80610f0a3ab401f92b511fa194c21f86ef127e3e7a216d2a11f2e18a40f385fd0832108c03087890ace1e1c1db855d0aaa07b4391851d0bea3e9c75686410e3600fc9348f9e8473001c7be92a11f2e108c03087890ace0edc2ae855503da18747798723264e3e9c78f83ab07623d541af823918d50a3e574828f1cca172c2168f9a8b971e243c19568885b3db42418ceb04d63cea147c0071efa4a847cb8f6d15d20184769804d273e3e6c10583010c3a3e8c216831f1d5a132401f828f115a24842e585d38d0e1a24675442d800e3df49508f97009a082c30e8fa30bb23b4c7cd8f6d0bfa106457480610f0618b42168caf0f0e1e142e995c31f4d) (ReplayFast.packedGroup 6 0x1dc4105957107021e449278481081d20ee00f8017004a523c41d953312d703f44b1c091023d20ee070930d0bce177c00f94090cbe2a34348883b0b56265ca3e46918d222a5a469c54d0bbe17c4ad847ad803e179c965802501fa03842119263246e44ec8578e9323791e465108a9d0eb629e239fc0012ad655f2215d29f2989100e2bc84b1027a234a107c7ad14710386201894d15061e4407084810e0e1aa42c285e70bda19f401b842b0dda517c1e680170bbe083c39f49578bbe17c43a5897c8f2303844a68a8308061fdc2f685e70f22523caa286ec924308fc114824120051e463c884030bda177c35d80e1129a2a0c3fb85e70bbe199438b479181c2253454184030fee17b42f383d128be22ac376440394721e44201877d129a2a0c2f685e728ae1bb2476c01f001a4a341d183b5000a0a02411d13f229e08cc7f546cba30a08bc8e0440381c2253454187eb0d96208c20183ff23a5208e8fd87bd880a46fa365c5a90a9a1df41fd89df0d9606e23b1c0fd023d1d7e07693e08e7f2634000472bab620c9a347c3cd259d112e1e6844a8caf457c2ccd183046a453228ec01f002e0242248c5fd0082090432b448581da1212213d37729c507661cf835505650436485842a8207267c0df89ca81c3040c3be93b511da038408681030ebe15342f685e7002e00940ec95990b0618b42c280cb26e6103c83590ef03521d8a0ecc3fb0b6206e447681a30f0a149c2128a83130e275426d84270b121242070c10d02061d7c9da854d0f7a03842dd8823150503863c288ed251a3e64a7f840f0fce0382086d3b50ebe17b42ef86b5021a23b408180e10cfa4ed401b89fa821b17b42ef89d70d6d040e9da81d907de4af4086851d150626b408189c50ebe153429389f9137616642db88eb152e49d419e8a068a3b0764086875f0bda177c0148017004a051c34786b50e561614068851c8e5717b49da85a90f0a27f2347c5ed0bce51d43734103a76a1d7c08681d9020618261e892d0820717b42ef86b5298e1e140148017084a10840a3873f150616a43048103251a127c2078f98820717b42ef86b5298e007c0128585081e41ac87780f50352427408189508c13005c01481470bda177c35a88ed0b0a1476207906b21de06a44d242dd8bda177c35a8585081e49420ecc1d9276a1fbc39f8a8283b327149da87ef0c1104369da810d0f9a1fbc3f481d9138a18220ecc75f0bda177c35a8a830d7e531c501840f05ba267c0ec896285bb0b744ab81d912f10b76490851d079249dc16e89668a3b25ac4d4440f8d1e2a44504868b14b1043620793b50f0a153408684270b165594a74410d881e1d7c9da85ed0bce177c211801f002e108435a89ff298e280c39f8a830b061cac215808d0cbe25dc7cc89db021a1472501c4250842565a4ffc9c513fe160c30449ff881e4ed43c285ed13fb179c94686e70742517a207d3b50b522a0c2d8840e93f327e454887db1519261e7c289de8ebf1d7c4e289870c1127169da85ed0bce27124fcc7db152d261e3af93b50bda179ca4986e728ae1df23b0c761152d1d7e3af89a48ec725440ee89868ebf27e42f685df0ebe1acc2f386e7004a005c06587628ebf4ed44fc89fd0ebe27ea4fec96703b22a0a4fdc587085527e64b393b503b22a0c2c2842b0742506c76349ef800a0a0a4f4c4230842239e909922508be492a213c4250842109c26d84d311cd278e00283b507460a0a4ebc58d0d691cfe0ef873e93ab28e43f08a8c93930fbc3f492bc938b1b9c4e1c0ed22e126ee4e581c5133d26b62ba856f1325265e2118421132e51fc22f899b88ce40624cbc4230842480c0f5921a932307dc000496b83b225aa476c1a311d9079e22a84fb082506460f38190931b27bc50e81f7140d2606217897f92de0e1c04a45998b2a16644e1497d8842109c4bac58909d925be1fa85b10372277c1ac8094929b07544d249218aea15c44c6490188e65112476c78526251e8e2c687a287330b2c7f4430d87320c32225c38108951b2e014801f06b21b2a473c58b09d9236e8ad914904663fd245ac83b0992149c2c1858b0b1215542ab842509b61242456c2f507020fa41ae44918bda177c00b802511ce22b424881a9116a034435d907903aa2a1434689fe8923266c4d488db12f2124446e48ad91ce17b42ef88ad1352236c35d89790d1a4402456c8b503aa22b2473ca5303aa263246dc609116a54cc46d899a8993132441d48b58c1207540e99533146113262648029002e051c87a48ad93fe005c0128a5301a202c482244c98bda177c00b8025116a239c0d488ad099227f40ea8a6b0b0e161435d8a7314a20344a1a48ad91ce06a400b8421004a418c068858503aa22b2473c5ed0bbe10844c989790992062409e91eb12fe239c4c381e11336161c2c289a90d762634346921691cf179c00f8421079a517c1c0897d12ea1ccc4c08213233d22d645a89a491b707844c348b58276264c0e981bf145a54cc4e248ad827629aa41dcfa910764a32441c99702ae25c241dc1a30b861822411c1e114711ec61e6897e8f5f20ec2db47ad953a1f4c54b47a3884a1084a7a479192ce075c4d2477d8efa26ec0e989708efb072451c47638bbe005c14293a104191d863ee8a388e5728fc52185ed0bbe10942138a490d661a1c7cc842b0ad61cac525462d8b0e))) (q (q (ReplayFast.packedGroup 6 0x1b2672d80668c5f18bc00283b50ace0e8c2aa878309323942317c62f1c7e3922317c06b1c91023e00b80430762158c0f788b900de023c22c81312961180e7b68f9b0c5e180c312862900cf3e9c0338f1e8c5f00fc7cb46038aaa159c24b8005076a0e8c14186032b5611b40008e3d048201c431784830c8f4fc4732462f820630fa301c005058600022ebc06f27e1103e26186bc85871be4301804104ce4df2034c7231b8900fe00b8fa9000a1e241da8787074601a40f7863d0bea199c75193af0c221c24141803f1e763db400b85550ace125c3c3878903de17d42fb80671f363e8c7d3871b1f3e001400081e5083219b43158807120a214445786471cca08fc0668e3c857b09ac729403f9e76005c034863d1f52199c1da870907560ae49ef806f277e1cac00283a31d460a0c3c3878903de17d430882bd023e00fc16142bd8756157436489dc80d33ea43c483b507561e1403482bd0c76508438482b30dc90af631d85d71d464ebc79d940108620ed41d582b5000a0e8c1418f6d1f3e0af47c9846b1c790af6317840f04ce234c15e8f26881f158c2aa84e5000a3b8420782951a4918be2b1855509ca30f466f88d3081d175eae283b107561b441b3863b000a0ed41d194011d464ebc3328f1d050617dc79d83331e0a3b847808f0b1d7a3bb478382950c5e19b403284190bad0cce1d883ab06ce3c7c11483330efa0d047d3477d84523b643c88ed48667314461c8295110501a67d487a30666199c37787090e1622d404980ff0ec23cec3be8f9f1e3e01a44f082671f3522d600288b5119a234c77082331c4d234e114823f1c5523360028f0f1dca08b471748b5800a0ed41d1828307560ad43c28e3d116a31fc62a8c79187a1b344418f46916b388c3008d1086673ea419988390f45214e42988b51a861b0c6a348b58d9a1b1c6fd48539bc234cc3628ddc9073158c2ae851f000a0ed41d183ab0cce1c2438582b505063cec78f883910a6220c14a8c5518ae111462c4883800a3c141338fba90a700147454839800a1efc1148ef91e0a3c2c279829519751efe6208c3d088a31123d1cf1b000a3bbc1da83a30756199c79b87090e1608a415a8f8b05063e1c3c8c29504ce30d2199cf7d25fe0ccc31c87911e3e20e442e92e11d464fe479d87611eda191c7cd47919e761d843bec2291e3d1d8600280008e931e1c3c286390ee11cae2ae856309ae019c292472380824ad4970803b0e6207ea316c2950222153230cc78707561e141d8835f06ba18e4adc45f1800a1e1c1d187830762183c39595128bcf1efc3b845df875a0e7c193454d84820994552451d8f061e143fd44c9802e02f48b0443fa1623f440b98fd8876f319c1bc8c7686cb0edc1b24425802e18644da4423802e214c006442180264e92107d23b20ce120c903410d8396075458540298742559495b4017802e259c01481dd147103861fb88cc804b16bc242401f8b521eea00bca47129a2a0c014862d002e00a400f87611519007e00b85e70bbe197c4a68a8313d215340148423084216ec08687fa802f10942a68017004a147400f8791087d00960148a2303a6262200fc42308421c8a00bc01f002e0094070820f0f465204068420f8052177c2f8877d0b56170c2c187490992495a070c51d0241007e28e8017004a007c2d4820f0f465204806401f823e038400f80250b86161c10794f101a603f2316c62d0ef920ee2aa855d0b85083e014820e8f630f2c0d547ad8b621cda3ccd0932aa2479a3abc3eb254d1cde3f487c68d9738dc1dc422b91f208ac11e82410452466a115c6cb04564f2a348c2d71fd117b611e8000898b1be49bf448184da09948e64029805210964a68a82881f001477c8eed098a3c1a081c0050002099c79d40298bda177c2a680290fee1fd42dd85b902061ad4240840f1f323e6c946410382060f3c070854d005216e42dd87f7261a179c01284250cfa00dc94683ab2b661a44ace8efb25f64a9a348c0e1151a1eb439b442591da12047bf82dd2519040e1e7854d005216e42dd87f50fee17b42ef88ed018a1acc16e843f03460ea4081840c85bb0ed44f74103805210243fb87f50bda177c2a685bb0b7223b406286b301c2108c210810313c64a9c21f8e1b121651f2081c01f002e00944b54029803e00940818029291e54cc07e883a805300a42c385df01c2161498685ed0d761c4c34882dc820700a42c28025002e032c2c385830bbe17c43a480e10a9a153c9868103003e0094a4780f70ead040e07085ed0bbe1aec3898691081e22d493040298bce177c33280290c5a007c00b947d0122265a014c10313ce00a441d87ad12a2071c4b8402981c2040c4f385ed0bbe00a400f8017084a108401280fd291e517c38986bb07760f3433e8499028a255c05287b1134a29bc2bd81ab108e24f454b857b0f321cc450e47b19106264c09e87b0910704ec537483b803e005c4b147ad837e07444a947918846108470c8e3a8e47388c7be410381c24c34348883b0bda177c014801f002e00942e1855d0b4e16ac0b581030d661c8c068840f20f2440489c81a911051c8e2f385f10ee20f3ca47841307d21e443d641038206038434885ed0bbe1094210848109321ad406289670e464952348c691151920ee2f685df10761ad446980e1261a15342f38029002e17c40a381450a72) (ReplayFast.packedGroup 6 0x19340198e4318f903367d4803300120e8c1d5803f081a4e04049945728f900fe9df864d217e0d8a01ec049087500ee01d8033000a1e1c1d18783076212441b587851b8e00f401f8009006600143c383a30aba0eac1d885630652358418493bf11e2147c6de81cf06c203320e7c64d2b36390a066cd810eb60db47b1405fa6020d8410f403d86d631f201dc36b007e0024019803d1ee24efc0028ef91eae09142ff87870f063e0445893950602033447e92b525c200ec40f84c30ea218547d682671e7900f600b836b007e07bc00480330aba0eac24b851d0bfe017c7a68f69048a189c9ca88fd11f64b84996803d122206647528ec91c6a011403c812700563ccc4fb8e5f0132277202fc1cf1ea2017c1208f3080bf189c2ff834b272a0a2c71888fd11f63a84112932d00bd073e2ff87870aba1e142b18245278e0b0c182834b1f1a0ce402085ff0f0e1e0c95a92e10076207c0fd84c306021d4430a81cf1f0d0c162ff87831c72392c4589395060223f495a840f00750b0e12285ff0f0e15743c2856305860c1419cc8fd0cb223c47c74305860a17c475442c3848a0c149e385ff0f0e15543c1856311624e5418088fd256a00ec26185f11d6e0ce43a88615058517c62ae83ab2b3e089609380450449147600281971dd1125e9df803e85873ac474e8eb90c4a0b0a1b5c009007e3e4c23193bf1ef9073e1338f36807f00240e7803f001200cc19ace1d18f9073e0198005001214740e7959b07560e8c2068e1d0dde0cd41b58f5507fe3b947878e9d0bfe18a4a87803c86d700141d883a3064e0eac2aa87830ac631a462f835f06720c2219ac3a3000a0ec401983270756103419a849718bd0cd61d1800507620c9c7aa836b18cd073e1d583a3081a38742ae83b106ba06e40e78f551e3e0cd476741cf8aba15546348bc3039e16fc6374497892e0c2228ec0332b663ea224bc7870aaa1e0c2b1874b0d7a186c27343398d7a4e3c27343339eaa3b3c0bb8eac819b3d5c1838fae817f014c19d40099f2e00cc7d480050f0e1e0c05f80092a2656cc3858f3b019a0ccc0008f55060e3e8a199c005076a0e8c1418067186d033600280cd1c6208f471340cd800a08fc1248ee88013005c00287890f0e0e8c1d8832926ba17c4066952d0bea18f431c8ab91072002471c40cd8bd2199205fcf9700663ea400283a307560ec420680cd065217c405f40cd9f5200cc7cb85f907560e8c2068005076a033428e870b050611640218622819b3ea401983ab0746103405f83ab0f061e1c7d49513006617e41d1840d0f0a1ff430180cd0c220124a0793c924f21474384892f0e920ed41d582b501221e8c03583391e624e7463340cd9f520eac01983a3081a147406686390c7a0cca066cfa9006617e41d583a3081a147438585550ace125c3848005076a0a0c1d8861906ba01bc9ef82b9019a188e15e8cca8c334bfc8b983328c070eac1d1840d0a3a22e430c92ff06671c241da83ab056a00141d1870b05063cec19987608bf30eac1d1840d000a0ed43c387830f0a0c04a8983090bf2180c45c851d0ffa1864384870b25fe0ad4141862306660002311c04500da049c0b7884f0295180e1d583a3081a02fa2fcc0051e623b941838f48861300142fc8ee91e0e0c2474b45f99ec20c1c1858ea08a43183429042bd800a0af47728e5904da3d0a2a6c63d22e5148638586b48923250430d83270e950bae5fe868918010436086955b168d023e0028241046a3b82034c0051dc900fe71e846f1f2500ce79d803f1f521e243c18069011e00cc02482eb0c2e173435a86ef0e0e42047328005092200047cb862d1e3d12460028fb71e0a3cac12085ff19c9110e12082291e450bae01f80690066023c1da855d0756110c037806d00d63c7c0de82b305d63a24149806719722b2406c8bd685d71d84038806f1e3e08a41da83ab00d60acc2ae806d011e158c17580670a4230d43df82931d090bae1da806f075601ac159806d0092023c002878907461e141d893d705d61bb42ec863f281e0d9c26f832f070d110e034869300650bae1da83ab0e220ad47cb84910886045417544918e22110c0338f9f2b963a22221c6f91f350bae15e8cbf052a3e7a081c071012100ce034808f007e0014019810300023e5c27e82411879040e00280670b9a00041328e6480673ea401f806905d600cc033c1031f3500ce1758443000a3e5c0008f9b1c7a09042ff80330df2019c46f42bd800a124415e8f008923099c1328e6a80cf214497086e911fa56fc03386250ca90bae04780050f121e1c3c186170b9a1ad435d86ef0e0e423c7cb80011c7a39947cf8f1f021e0a542a6408f800a0ed41d182810b9a0b72034c03f1f2e180c7d480050f121e0c0008f6d0c1609041758f9f0c461bd404785f910be124447e847d0d7618540348fa28bf30014000824105d63e7c37a86231eda56ac2368e3d00e217e44fb86468bf30014000860b2a1d023e37a8005000209047b68041076a0e8c130828111be2154970887f11fa217cad5846d1c7a010c038808f011a3c7c07f829505cd0bae7b6800500021e243c187850e0e18bc71e846d05d6098435c954f294211f41468fa31c6622a495a86e911fa17e436442eb88da1c1c002800100821e243c1878505d6237c23e885125c201f435986e911fa0a3430a85f91f46)) (q (ReplayFast.packedGroup 6 0xf9494147378b6240d218dc00506350d2e1da834a8c0716b42fc87a8819b1fa4066873685bb1f947e441f3a7b2180c8b84089940a02240adc6a702b502260448a0503e61dec47c8027802a009c509945f07d60b7447841f3811228143bd883503e624144bd81d112b107ce3b981f30f4e55023bdc3cf11f11dce43f8a0a82b70f5c42f815a8d4f0f5c353467b818a4212044c089140907ce33d887f1371056e0f881f30e46242a044c8f9079e4cac33e803701121e8c3fb870b0ee60fb40ad477383de07c40f981ed0ef60ee4204822b0ee51dee3bd87728f4754cc3d1415b83de182420987071f3e0a5478f4089879e4cac33e8037125a056c41a808912223bfc498927303a225b47da895e925b07c40f9878507de0ee2044c08912d20b445474911929e0224168899c92171e0caa5490583de1d5c47880890f0a54fa47eca1514221f3c50b48f990fe28d241ac5ef0bc207c40f682810cc64caa391c72313d9195e0f786570e76465411791e08e7708a412091b88e471cec0ad838907e61b9641a8e69130519560f781ed104608a411f8ffc8c131c8c033415b8dca1e8a014ca89005223e43e687d5146a182454c402991f229fc0148a350dca2732014d4ef0052161c3e694c102b500a62c387cd0051056e47c87cd0f0628d454c8a6114ea0f44a3a86552532284c1f480dd02b6287a47cc8f915111aee2f785e90d7523e63f08a7f0fae53bc54c46a78d4e4caa478c3eb0e4523b62d487a491bf134426048b5916a27340e089a0916b22d4372c1a30f061b9246dca990fae2a2245aca3503ae2682458d32b1d461df2457c3cf03de1d5c1f5932b0e464a4c3be48a98fd6277a41ac8351341220e12986c71266229a43fc1d31341217eab2932a907316ac0dc4835838627323dfc58526dd1eee17894a28f4f068c3d342998b1a562214bc299052e461a3dbc5970f6d1e9e3c283fb25311e463f08a8882d305a44f98a0b05b628420b4c16913ea0b3c500416985820b14519406780ce0fa43c883eb07da007401381690f4e07bc4f689cd1426084c0aa910c8f4f284c50282bf13d91e8e4e681bf13411e4603383e9143d1b7e3e78e608a43134439040678dbe1e0c1d184130bde019c290879080cf1b7c0338a048f2327b43bec1ef03da1dec7a08ee5045e3c3a3bdc1ef03da023c2218efc8dbf1b7c0f881f307a20ee401b867d19ce068c0f781ed0ece395c3b9c973135e07144f246df8dbe1d9e00a801d01211cee0f681ef045617a42f086608dbf1cec3b38773079a1dec2f081ef0be607b43a586df13d91dee0f781ed140a1dec4f6901104ce3fe4119914c8ef71e34549477388261d9e39d81f103e61d9c1dc81ed03de395c0d189af12e627c44ec81c50d1229fc3fb89ea8ecf102c3b0c9ed03da07bc11587518bd2178433246df91b61b7c8c8822d201d1d0607682b28e7717a42f08665006e4a641e687410e7628123a4d143046a45ea39dc015004e05144f681f70e7607bc0f690b9216e08d4861465783de07b432b4741879a286a39dc13913411cae8b391c304ca417a393d009045a4612183d0df21fe0c1c862472383e207cc1e7932b2aca0ee2372c3ed07a24a6236fc23f0452401236bc6d703c207544c146d79332074c51741938326062c0ca81971fa1064e0c9901503123f520c9c193030e436a044c3cf002a07c40f6802301124caa368cfb5108a4cba364c58529111aee4e186e701a51a5e3ad86468d2b3f4c873846121c519ee33d81c3039a253a33dc9830382256a32cc659136e0364506465981ae036c4df465594c21b0c544464785e2550a087c695021e1e942a7855b256e0e7c33d410f87360e9c95b85530cf5041636e87ca820304040828fcb021e410a317caef159a2b3c3438ad2866b0ae419a82b285bb00141da82dd05021c1c19b40cb8032003c065462d87da539a313c77f0af22192312c5ab092d12b622284ac8c4709743a0461987ee03b40da40cd819a1ea2301c0e5002d17fe25f81610a4517e63b48765007d109612a84248beb0954962842585664a5c21282808be316a43f783ef0f5109ee2d687ba84ef09dc13d83b88ac708cc41a451d8132012c00b44fd8e8a5194a5d40cd8c7e4adc33880cc898b01dc96d44c387ce1f3ca4b44758b4e11d224bc5850b8512563bb824f0ee1110602784950882124630d866e889f19cc207c09d08f5005e00b927c8763005c7b3436b802e3eaa1b1c0171595058e00b816286bb005c36f40ef802e03ba1a5c0171e510ce600b8766866f005c4964335802e26d2199c01729790ca600b86d68613005ca804305802e1a5a161c01729f90af600b94b08517005c2274223802e4d6a0e7c0170e75053600b87a6819b005c0a6403f802e17d2015c017005500ee96c80338bc611ea004cfa90066002401d803f019a073cad68f1f039e38741d883ab06ba1dec11195b518e1088e7b1817d1db9073e1d883a309fa19341b187870aba0eac3c28563081a22dc9c0835d039e149432683630a7a137c19941cf8ee61dd42ec884f266903360198009066a00fe01f81cf007e0334004855d0756567c145806f0446116445b8043076a0e8c00282810c9a159c2aa878309321a8439382bd098a0cda112d4fb0a7900fe004803f04490a2e3c487851c89089600493bf09f9033600493bf019a13f406681cf8012) (ReplayFast.packedGroup 6 0x29ec98686bf033a182420f841b083a189c46284a514b9067e2e084a70b3e14140cf81570c1215ec0ce88350832107c20d85010d7623543bf88d1153e17a4265419f8b3e18242bd8835083e106c01585f10eaa13fc0cf88d48a0b18242948a44894f291430485c1106a14a42f785c1106a182420d841d11fe567406a814f094e299c41a8609083656740a7857b0832107c2f887550a0917be4e9930d0be21afc3aa85f31381133626685270b8913364d184cd0bde20d2304c749146e17045368a9b0fde160c3bc45f98be21d5498686bf14c617ce20f841b083a166c25288d909fd17be3f78a9a8b83268c266c835033a1e0423f8a4514ee1d8c2ce81bf139e5674316814f152a160435d447f88fe14e4536883508fe1824ace85170be2268c2e0857f0a4e106420f813b099a233c54d819d083e10743c086e5112d17064d1819d106a11fc29c85270b4e106420f841d0b82125c527857b0276133446785ef137a567428b8a4d0be2296c3c087988b8311fc29c8a6d134611fc29c88350fea1b5c3f7819d0a4e107c20e85f30b822a7c4678781112e168453245f3833a107c20e877f0d4e233c44b86e5153517062bd847f0a4e17ca23fc749146e11fc54d84818fde171223fc749146e11fc2e287f7151511fe2d388930e92120451486ef0f56224c2d3847f0b0e1fd42e044818bf212040ce86550f9a1f3c2e08587134d17e62b685f90b8119561ca865489031b0c2d087810836107424088c5094917e63a485f90fea26142bf8a248bf317e44d3857f14ad224e2d394b6906b1d2451b47998b42225a35dc41f08361aea39bd17128421cda3c8c74501c51df602788788ecf114c96d85d9001e10f23b1c53114ed1d862948a768ea30124038808c8e93074c4d14655a92e4a1432a472387ca4f0a372c5a114c51b5e2c0857b14e11aee24088d50a011a9e2c085f38832107c2f945058a0a04ec46a868391a2133232bc7f72a6119562d0841b083a1b0c252447f883210745328a67149a297c3e7868708fe263a304c5ef139d180e36193c28bf316042be898a8beb1a1c77f45f3827613322f7c1bf1345067e2cf819f09021dfc0df89a68bd31ca401845e18bc2036c06b8c1a8bc334dc06c8bec899341fc26487df0fb23852264d07f099236ca28ec6830e9109d613a831a81df03bc0de44c98fa236d2240c41d083e21921d8c36f06e6357a1bfc5870cdd0d76ab08480867335c46f987311c110cce2d58163037103361f783d10b1a0332194c233047e452a184c95108b10c1607682b685930d641c342c38c2a19cc0144015802a17d215ec0151299033600a80cc8517005430141f3802a07ca127c0150a3907c600a85f883df00542644017802a005a0f6c0150761058e00a8162839f00541ae40ef802a03ba0b4c0150671056e00a8332829b005419440f3802a0c22045c015060901fe00a82c280cf005415e4065802a0a2a01fc015039d00ae00a814c8053005401f4027802a00aa011c06527d500761bf87a0802b1d8447c801513da17a403383cf116200542048608802b00741fe8015004e27b42f485e103de07c40f686610456195c1c5838911b61e441ea824f0b0e4adc4d98e56803b00a40134015804e1a9c03389ed00fe1d440f781ed04560e240f8838b07aa1c5c4d9824f0e2a17bc2f480150f060074011836307e21bb2044c1a9209d01fe01386a713da056c03f837d0ca901fe01387830d4e019c1c583d503e20e2475986e4804f23e403383cf13da4cac33e807f125a009c04488af011617bc2f485e10cca25da045c9ed106a23f416482cb12c1022647c8067079e27b4995867d00fe24b42f785e903de005400e81ed01123fa43be808b11e225dc41a40898bd2178433088f900ce0f3c4f6932b0bde17a42f081ef0be607b438287570ece233430483ed011203cc0b48892811323e44f681ef0ece233430483ed00ce0f3c99587050eae00740118762804f23e403383cf265609844b689ed03de005400e81ed0112195c808808b106a045401387050f3119661f292868543136c29e41698cb225920adc067146900a645a815b00ce256c4fa85ef0bd21b5c37294570b5625c4505816914661c8c01486bb04a649ecacc8a3b144e03544b49281054125de376871492e7160c29e49718b564e6a4b6c1f103da5054033496b8d1215cc93b46bb8fce1aec37249699f6a52d450589b903de07c40768e8c92cf094c15047918f2229fa476c5670939208e1fc88ec81bb037457b472787ee242a32ac1ef03da208c32a872689d733b402884ea92c7163433746718e2a19c438b495f83fe0daa4acc79b1041255e307860d0eb9254e19093ac92a3004c007816e929f011c840494d834a0af4ac14941a632126a488ccb1195e1f4c63b4905920a2c240e98bc4920b06fc0e48b268323064400045f587e20954159821b0f060f5c2fa82bd034a548a2fac3d70f060fc412a958305fa17d2240c48120a51ea61f287a884ef001413b44fd8b1613f23bdc36f2a4d158e162877a80bb01742b1410f8fca043a23ac53908e917fe2d785fe820b0fe408246ab8b1a1aaa1a5c3a70695113e247844e91e7001477048a5800a389a44fc0051df90cf63ed833c90ff4cdc7a5434d87e20d3242fc5a111e51ea616294d08f4f167444f40559e0601523d1c005267d1dee1e488a48ee7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146432780d50b660a2c0ea85ad176a2dcc5cd8b4d07be165423986c7103516b65cc8bb316961b1c3ed88ee8a331fb44df428b8c9e0fbc2d681b902c210741e795450ba20a2c4b581ff050224b414283ad1342176430a832f1136050c28c49d583962fba3eac21323191d861ef876089d707542758b8e8ec3084c14e44eb89d61d840ea8b608ec313ac3b089a313aa275c32780d529f61f540ea8b4f16aa27661f0946c93af072c2758bee93ab07545ad43e3858a094c1f184730d8e5322275c761134607545dd81d503962c6c32780d509d6274e3ea8bb2939f1fe4a9947619372268c3b089cdaa56271a4e5c1df15611d864d187610c9e03540ea84eb136703645dd4761839630cc0e58761139630c40e58be3298a26cc49849cb9346272ca9989c69397268c3e681d5138e193c06a84eb977613ac5cc49c7839642224e2c68b28c1270670887db1c2926fe1f789bd882613ec04a44198faa1f4470740ad86ea1062055c0ad01562d2a4ddc7ed08a914ce2998cf4936749cc7da8c1c852f26cc14b908d052a421a4dcc1d516b926de5cb8b5b0d9a2eda4dacbe90d862fca4d9d1cf23560a4c84f49af8f9e5522275c3e509d50a6e1b8829a85a31f3c16845ef8fb617ba289c5150a25259e162896686670fcc19944038a56100a34bc3e10d2d179e31f85e691f323e476148f191e238124d6c06b1c7d25ee3e4825507d6560c1e7897a91070b1444149ab93c63b4234bc1590d2d196606a86589353030409049a184ae096423d48d9a14646bc14991d28e0714cc5d144cd8d8e1c0a145c0c101762362143c3d30516268414381ff0402095c12c84cc934f04ec6ad47038d161c0a4d2c0f30371268e0f0899c93430a2c142441f877e107a477c3c9058a23ba4cfc7af1f691c0e16287029037094c162881a933b07545c0499b95ea2b643628af893331b146cc4997a43e491422f920c932b0c6ca57497d806e25f4ac140dd81ba2aea4c2c047008a177c96040dd81ba2b7a3aec98500010bfe17f875c9307260c3734993842e3314141498fa0662636898817521e9262e6f58d510d9a384206cc7d1130d035e06b8d3901b22fba4c4c5952915088e1118280930b56044c2498783aa2ee24c2d187045e472a4c1c2591eb50bf61f482fc857703ec7d082ba916b09541e788b48f3b1e7434e944692fb19f47bf497b86360a024bcc533192d25de2a793ce91371d6444d496d8b5a45424b5c3ed29f625a61c3840c8cd31774334458f8bba1764ab6408d896e24242c7808c9213012402284e69137226c373458f80da01c4a4645198b5e068c3c287e91d7e163c28c48b5a56622d4141451d8a3a454c8c4822f23a9224ea8f82868493224ca318249121125968ca91e1045e457a4b0c3ed0b5e068c0dc81ed014214424adc255079e5254959494d8bb24b92379d37f0de6490c37a924c8de71bcc37c924490b3069442c492da87e0a12338c7150ce21bb2484c2311ffd036e8058fff046a40a206bc0db01ae307247ec46f08d2406247cc8f90fc21f7c70748f191e21f843ec87df1c2523e66d687db1b6523c647887d10faa36ba478cdb10fb636da46ec3d32511186e2a88e868a3f233c4ef40558872186c02a427b83e209ea219c747086501ee25b851f00f64ef246dc2132311236607993da8ec71d8c61848d58aea15bc5bc48d1886a031c24d4863a7da0a12289c51310c51c9e12a8726919f145c9ed48b5809a4d9a458c049124d22be0d2945a913b2a9c556813915c5226e12c8286912f4efc8d24893a026465c11991be90c73afca10844c8de340a481686f1205519de33b80a108f50ec643183b11afd22067d087a490c70ec41bc8d58906b143c40646a39abe36cc3988d9e85170fec34c86a303e20a2c3838ebe903b2bec582873115c9203617a836683d751fc0f5899b240503be1fb80ee886710ccaca4807804212fca2347bb8d5a1d3a3ccc2fb12151de68aa8ea28ec730843988bf68ec330cc3e88c308ebb088c1dc474986de1eea372c1df0daf075455846d5aab20e1a0a5c01b001e052a360c6c727251aee356869d005119fe360867f0e051a9e363948a8d0717ac7d046558bba218a243c429090d067e0cf92f48c8b1b1432c4609a53e1e522f9c5f30c11189e5ab8b6d04262cba121c09304850bf63c382fc833f24240cf889a8c13067c44e45f9833e201a2f9c19f10190e3e1f583cf04aa22043e4438d95fa07445d442d18d8a1a1c16888ef0e060e3c1c6927e8bdf0f244b545e98a7e55d224acf15092917063e88dfe8b3f16546f045298fb637e2282c7d11bf91406a72821f00f23bda275c6cd28dd0f662c289e6840f081ca2484ea8537221c43783d9058e084c14d44ff8b1207bc21a8b2888b7191422d44cd83e2129a0cfc9a303aa067a265c7cd082500fe2c5803f0eb9116e961845b00ee1132254c41d24f5043e36a810e837b16bc07981bc83e70fec0f944a78b5a12dc1fd80f31d7e06f4a10852488ff165446e441fa98a0b0440e441d81d20394013441b81d253da0cfc19f150110661098348833f10640cf85c1135613342fc88348833067c23f8994833f182423f819f14821d8420e86090af6106420f86830835107609d86088837129c0cf847f106a170453e930d0d7e231452e841b083a12a42d180d522e2271a253c19f08fe20d42e08a7d0056) (ReplayFast.packedGroup 6 0x5552223c0c11dad0fd61fa8a0b1a920b1c65043f59a3a36941658c74802b017c50983f50e6a557c12a81a301c203b439389c30c324a8c00a951487eb284c1fa8d71088e017c50983d72a4a12cc4b5955e89671b9c2238d4b1b0e380c7058df705e21b149bc444780be284c1f484470fe654c2223cd4b1ae21b9caaf94fb1c06373c02f8a131c16376ca9987cd1cc2251c48d8817175a0f0c1f2819d0f02250c0f4883f0d8a04e42bf81ab015e029c6518de51bee0b2c239867f122e21942528685096612d422346e780be52445094639934215aa2e0c3210405105635880c5050a038c98b8415024116462ec893f1e39162e37389f0893b16742e043c1a5021d82087c3c104a61e9a01fc6a50fca043c16e803f07361b6495886390e19112622492d8882322bc0f7405f80be284c1fad52b2abd0f1e0f78a14869b0fcc20d88670369017e02f8e02860b4e7c63681168553318c1788c6e80bf284c1e8834d2abe0fb44e4805f26ae009430c94390eea25444f283051946382c39c8cfd1bca0b5c36191df23ca24fc154820b232608bc8ae43059226135c182405f9426557c1f689c907a2286402f84130f9a382c6518cfd1a96361c6f2876125023ed2139ca1918b6329c64183f51915017e509955f13920d341f683d10f060bd475994fb0702162c20887cd141e09cc2c68f3900be1272139ccfd1c1609cc6a5405f87020bd41f480c3282e536c0a388ad0036017a1a6d55f14260f1ca3a87cd07a24d5c1b489c9090a009430c8591029e0d3470587391b0e0f843da894b11220d1c1788d70869b0f1c30c80ed069a106c433c15f03de04721e3ccfd14260d342c683d1299a272407d8d7114322844651434d94260f1c1e89357070e0f1caaf80ed0346284c4e483d10f0613e41a643e3979e06fc59843c799fa219c50983e3078e284c1f184cd87da0f444b443c787da53ec6a583d1078e132c139cddb1cc2250c4a388691236373c13984cd17290f1e5d88dd1078e37a21f1cc2719fa352c6e783e31bc9219e4e48a12878f1a2c139857f016221b4450848884e70f1c13946a7878e1a2c05886a710ce532a508c2d71421286650c92e31a9d28663628d349427284c6d34a1783ee2f3a50ac49b093a10d423c80269427074c5d64367a7e60d9a451c0ed023d1e9e36687a6892b07dc6374371834645c41fd89df01a63b7c24a429b86e20a6c4514a1183ee4562507c79b1e89283636282cf23cd228e451932e94170b841678c5a94130cb43cd8e7a940f1a342134a058bb61992501c5870fea170a500c5f10fde145c2e249ff8596435a4fec57d084d15de2bf857693f7515c98685f10fde18fca0c896f0eed27be12982c129f1278603393470241233e45488cf294d274e1e5859d135d26962cd94f28aef02c424444878aee11cc2434989888e12924c0c5af1349168e06a811e87c7168c1f149158fee54ca443c6a103191a5e34b84528f5b3c0c3e287168f330bd4197431986325442391c3d70d5a183c33746dda41248e4235902885ab4b6419882d48d2f131422445f384aa0fc43cc44498c824efc15b43f588e61c8a12fc3f504bd111e22384490be5162e2c5874529b914165e3815913dd13ae4438696872b13ac0f0899d05160e5436e8505138e1f34303d5330c0d141628283950e6707544e98bba8dbb14141ca86cb83aa2ecc3ed8bb88a0b14144e3899d072a1f344c0426f83ee0afc13745d18f9a54c22e0c1590eb645b2282c39501b2271c0ea952b170113e612d85ac81b3036427c444d8b82141470041058b6203b436e8105089a0d6c15b457187a63aca1cac1e1072911fe1c0930a872b077c1ca8571051616cc2e881d5138e45c406a873308fe20bc5bd89c30b2614bc5a88b770b6e23a495d86a70d962dfa23fc9c70516174439981d516f62d045c1852f08fe2dda399c9e10a5e0a2c1ca860703aa1cca1fac09f07e91b2ea8587e516a2277c0698b770d7e262406a844d122a2362303c5b107f64cdc9ed917103461e141e887ad0c0e027c36545d1933a0e5414586d70ba207542b889c7138645c406a8ba90b2614bc2db859311d24aec5d98b5d0d4e2e624fcc047024127d64ef89f38d06034a4f8d2df1d7d0fd62f58ebe84033e2456b88031dc505a63c283d31d66095c1fa82f503463e2410081ff02d2058c75f88350899125631f8494872b07841ca434d87d20d3410149ef8eb652e21cbc213072d0e56372839509f11ebe0ea8b8489f307545dd439593c21ebc29781d50b2615c45d985b711d223ac93992bb17321e0423986c30f66525c25284f9072a21924f6d4391a15278614589e093d7462c6bf47af8f5e26724f4c1cb18492796076946b0c311ebe0ea828b0f5e1cd45d4852f138e1b6c39947af83aa27845dd852f03aa164c2b88b5d0f5e3ed45cc49e183aa2ea2399cb99169611fc5dc46db8c3212142ae80ed07ee068c2e492c5071e01e436d873293bb49cc4edcd211b6a3ed46cd459f8b26167a138c1f704e1275e1f0860285170a2c37249c1999e545c66a428b938e16bc242828a883310644e049bf97c21a3461648ef843a0e1a44dc0e701d6009a40dcd77298a332a30ac68716390ede1db837b273917be5e981f717c516b608e811f0086034228cc6c7058a17ba145c28b09d707545c7428b8dca26e44d184eb1392268c27589c729f6)) (q (ReplayFast.packedGroup 6 0x200485490732456025c03180df106220ac0ea80b2820b0c042f485b30e1e3f9c4e180250b2e2004082845703c20cf486e85b6820b1dd408281e113d61eba19ec8e911d649cc93a871d03aa0cf238eccd913823372370c71d0dc11c3e18085e90dca271c01294390c3203b44a8870d88b2047a19ecb83067a2dfa381c67d006e0e42373c4d107211b06039949a817b087440640a384b6039c23c80bd01451abe9dd80908b3f4a2c08f4599a4ce1b8a244c9650b3e1662102c6870911050e0a1820515a9167e39d89648b2f165c2cf46aba5ae2182352c55128951a6e4d694b28d1f011c5e046838df2090462441058b6614ec16f925c80ff03b403f81050ff9189e29f8ef08c472fc431382b6882f4bac20b407f87aa1a949f787430e7a053431182b70e2218f403f462785664a8c49f86410695181e12a83d311c517a60e585e887830f941e087b68b1b163436686c7185d16362c68c1e8bd301ec844458d8d8a306a2c5c597133d0b761ea82dc8acf04842a3d38b023914ce37686370e2d146608e94830241132e4ea807b80f626e2264c2c50d8112de3f48606894f0f3c4b5445b8bca546220bc5b107f61e142c485e910fd0c5e40d8d6280f701ec15dc1d516cd0a763ad8d58853335e43e88d76850f0f2466541ff845631b416641e388b624a475f40cd97662e645a58519177101ee0f185b107f607840d186e527b64cdc03d83d303fe26742179439081a38dc7c480cc84bf16c41fd92e90a663afa066d3db07f616c499b816f025e4bac4a888e50f0a068c2d9839504be16242b585e90b16254c8aa80cc84bf16cc16f853b03aa2ecc5b88b350596236a0ffd17101ca16c41fd828b094e0a1c4c088e5088e1abc98f81ff019b07543ae8b3480f701ec4ce83cd287245c407283fb0b624cdc9ed895104be07cc1b5942480f745c407283fb0b621e140d1828b130201ec1e680cd0b124b9c25b8143086a0a6427683170819033614585b1019a0fec21783cd094e45c406a84cb03aa1c0c5cc859517661b1c14e88771696146416284c916e501ee253828b0b66151c20b807b10060aea20bc5b3082e45c406a8abf03aa2dfc5bb8b4116d20b14363859507be1b0414e88768a8f0fec2d8933727b605840f7917101ca260438787690eca022c38642bb8b620fec3c281a301a6277c15d8682882f1f3420b88f88a6745549ff44c987be1b021cbc6cd13310a7646088bf0a8e16da0f1c1e103aa1b945c081e30b1a13220f1cbbb072a2e0437383ed0b66078cac385672872561c5cc86cd1f6a251c43a8b4b072e035432783e5053a189c2978b991f6a252446086cd164a14142a28532872f0f944b39393057e2cca0f1c3cd0b66078c3fc92ce854b1d6c5b841e3872a0f34a1c8b990d9a3ed44a3887503c60e5c59b8b4d0ec22dca0f1c3cd28720f94a3b80c504a2047406a82a503c62cd21cbcfb5128a222c4a1927507da10341b483950d1e1a6c5a28b1f072e2cfa34dc6cd1f6a251c43a8b350c4f1d845b8429d8c4e0a74597468f8ae60fb42d7864f03724cdc072816101e607bc0908049093619f43cb865987922d2a2ffc6c71b3917ae3ad8ae68b83077cac5458d87aa1f3496744c98f9a16cc34784c88a6716dc2c682df0a6625e43278253057e19622c6c5272a561d14a5d81f1119219f420e864f1be239dc964456781c61ac42e095908533159c9fd403f8fca277c2c68299007e1a9438e874f12ae1c5a289c0c50d52559c33d445787aa17aa20bc3d5082d07c680b8141025e115a0dec2cf058e2cca03dc3d50b620fec3c281a329761aac97385ff00f61a6c23c81430a2607c40de45ff8b1a17fa387c9df1d7e1c1c386d4b302411b9e2cb8595173917fe3a294bb096e0e4495f42bba5ce11dc15d42878d524e44062867b050e4fb227fc1ef0241129e1fd93e112da1db40b3883480f716c43c281a325ce11e423b84b7086607c4253807b0bfe050c27f46bb8fb2076c5dd4685a80a37ba0dec1bd01e6149425f841c8bd71d1446593ef10010dc62f583708cff1f7c5dc419f8cda067a27ec0c50d52250433d411982321d4a12fc785034638dc12f83b889671e141f681a3069e0d6420583b9013e3afa250c2f107be554c250430d85e20f7c186449d8fda25ba044c08921a10c46104953729aa50cc387413f8f2a1cc409f8310884b0f0c12988a703ee1a249cc44158eb21764955423b847641f2181c3c50efe0c0a18cd027062b23f436e427380e64bbc02d421fa05240042319020824f2f7c50b8bf480bf0044788401580be005420a8a1281df049c9a7401580be0f5c3c180152abe068c10f825501c203b41fb87271e2a109415980f10182019c32180790d7603bc18c854f2ae5087eaaf81a3002a017c1eb8a1307da54aca99840d0f9a1fa407d94391b0e378c10f850104e61d14a5d87a3065e0eb417b8281018213f420e87751d76352c8f291bb052642b2139c5011bc603ec1398685219e062c2a091b284e7435c0c5854123b1087e02f83d71426557c1f6840d002a50e4a9987e90f9a54ac0d18783062a0c7c12b821f297605040a18279083a07b408b89b11ded087e6f18d8701f6538410f867f0d0a451c13982410cce46d2139cde319263284653849d096609ca342cd871a96084c1498273194119fe6f180fb1e1a463a259c0d50c9e326a24ec49d289e) (ReplayFast.packedGroup 6 0x2cc23a1c03f19051cf601f8de68e7700fc5ca4739807e322a39ac03f1a511cce01f8b588e5700fc7014727807e359238ec03f1bc91c3e01f8c288dcb00fc6d546dd807e374236bc03f1c191b2e01f8d008d7700fc6df46b1a1ee433411790c08cff47f411791988c8f438c876845f21cd190e5bf81c9163118260e98ab08c0f1f4c5dd45b58c0e074c2da46079702072458d45ffa6da2bac0e48aba8bd716a42e289730b8517a60e88aea8b832e042dac1bf181116ce6d981c903a62c722c9c011001e165c07e45758c1a4c7a1a5c34b057115ce30681788a5f10eca0680491f850fe61fc94228a5b01c49614529807e2eb2135c72b04ce09ac82344cd88e62264a4544b7842641340d490c886ef3ed44228376895730c4609945918410c66222921e85d70bac5ec431586320c547ac86dc824f00fc09344a7807e370224ac60918f5113601f8d868833106422687dd0fa63842226cdad0f9e36d220cce0f1c2a1f5c6d94417807e328a1e0c03f19f90e5e01f8c26872b00fc6b8433d93ba24c20f0c03f03c10aee01f8d4a854b00fca8441e1892a33420eac03f1be5072e01f8afe838b00fc6d340dd807e365a066c03f1c1101fe705803f83c2075403f8b81019a272c4e38025007e03740e58ba881bb03b430c83eb0f1603742d987f90406517c1cf80e10566190c97d40cd938e272c1ca8575038a0a9406684fd16ba00fc5d48b4b173253ec3668b7107822cd2066c0dd0f1616cc06642a58f16037401f85b3039603363fc95330199077e36682a480ff077c03f41e7872e079a03fcbb917022ac420b8ab1007e0e5419e807f07a24d5c1c389c705760e5220bc417138e15d42664417938e53ec5d4803f01ba14b45cc436d818a4aca14ccbb305171b0c5cc41e79a3e1b0c68c41dba5ba1c420e2cbbb01bb268c37280dd1386271a06ec9c903aa07142ba80dd138e2ea425380cc838b07545ae86e5138e45c406a803f082e261c0ea8573007e2e64363836d170d03763f683ef01ba12744de40dd8fda0fbc01f8aa1039627a40f3809481af035c06e40df81be2ea20acc5eb160d0366036816a807f077c36b803f038a1cca03dc3ed284d00fe06c803f0f9a05640e282992b0e0a2c03d41c5807e1f3404a803f01b21f340ac807b08aa0e1a0acc84d0ae901ee03d8d6e81b30364a76803e81b30c0406c83870e66056401f807b0f9a115425b89e882b31f3420c845500f614a403d8dfc81b30c0401f87cd01b20a2c1c3958709fa16d4a7d8455038a26ca06cc03f00f603644e6844c81b300fc180807b070e12744f4403f8b8226743f0803f03b62eca03dc0d900f61cca06cc0d900f613c436584b7138d036606c87e11339036603d80d903a62eca06ccdad00f717a403d873500f603643e68fa5138d01ee2f4807b138e0e54ac3849d01b101ee4e385e9072a561c03d852f0b261f340ea89b316e22e645ae89df01a645c40ac83df0eaa1afc06a84ab0c8d07160e2800117a62f8c0fb8bf68be70afc109913c8bd300fc2e0c6bb1339162e26c89a6836b4b6ca188077036900fe82a803e89b304e409e8b78807f162c26c81db163600fc1ca44d98b16076c26c458b83aa2c441ca803f09b112ae446888f102e235c255452d839603ec20b807b03aa14b427887750b161b1c06f92528b172d843bd8b4e8a5b072c07d841703aa14bc2d9841b13721b1c278853f25b648a42228b86895b1ac49c8441783aa072c5d9436d8a5a12b4461836c867b031435883d7252d0aee076834c83970cf415d81cb03aa16cc7f3870f161d0aee1ca833d00f6170403f82ba867b0e542c5833d0806271c0ea84f10b66268c20b8ba28b17072c84481d5072a17a42c580ed069a2dc22c5c33d03aa162a2f4c77b1775162e2b9852f17762d742c58b98867b07541ca833d1345105e3f680950b1a4f6c24e80d313be105c36c92f28b1b03a477b806d023d14de2c6853717d90ef61cb85fe86ef0ef416383768b9717642ed938c8b831aa433d85b5018a4e82152c2f1054916262c48a14878f16241e3413f878604fa256c59b09590f8eab183e28b6f1f5c50645058b3a141226cc67f1701081e26c820685bb1f6c983403f85ba00fa16fc2df1ee90c5629383148b6b13f4aae41438e8e050a2cbc0c10c0d16560d285f28997132c6844575860217a22b7c7830f3902e64b0864e816f0694403401d8f0e0072001c0b9000602da2a2c35d0001150e9cf8c6d024114de2c689b488af115c560826b15e5115e8be85cb23ad0f762f7813f184108fe120823f20510db62ca85b6868b0a3c60540a9a5da02a219ed58717710b4e8f98267237d0b060278120819b03345ae42a586da0d120f8c99b0d9a1b0c56e410587b60f745b040df854a2eea051c0a3167602ce1698b2081470b041638b1e80ff0e544e3807f0b820c042f480b3014601fc2da85750ae615142a185b313860094a1c80df17562ef42828b7281bf03b430c80250e8a14fc08f81f1258d02ce03f85750ae602cc0f08b8281670c042f48aa91386028c2d98456814701fc18085e90b6a15bc2ba85450a86077c0f0958b11aa270c0129439174a2e7c2828b6a80ff1c3c5548395060217a438785b31fce0094051807f0a7e14dc92040a3860217a42d9870f1fce03b430c80251386028c23e80ff051a072c0828163005a030c29f85372862))) (q (q (ReplayFast.packedGroup 6 0x16768f3859d0b6d15ee37780fb002a15ea322c2cf03a61cca2dbc8c10d9616dc3f0459d858a0b6c73644858dde00543ff88f107aa121407682b70c320094360811f277e024444a80430b3917562ea88288a371be491986f908ce4102242c619090a146c37780150ffe23c41ea88a300da244c048804911cd17de39d86c30f39167691a910320f606a42ccc73b088a21922bdc8f10ffe0fd48f345578d8a1a121eac3d50a57074c5c343d5894e06d46c843198b36522a0dac8ff01ca06d40f6959d02c203a406a862d02ee515c2d581a30dde0c6407d83d50b0a18943df81ef109e1f342858515001215ac2ab86ef0cce15ec2cc86c70a56487c922848b0092119c37845999bda37bc5cc8cf30f5232322bdcdc51b8e2e1c67187a918f9155e00481ed03461bbc1e784cd024225ac3338391112a4b0412885570a56371c63e85a1059619122abcdef173232346ec86c5027627fa295c6c7132d0f5637781b511fe03940f6959d02c203a41ea9533079e019c42784cd12b214ac3b7896b0d1e0482295c3ed079e10340d187a312d513361e7844712d5108e781886287ab1bbc333862d0dde1ae40da831928ae1bbc07d86f286332804ace41b58dde27ec47f80d50c5a05dc0da86252a660c646fe8dff0f9e14aa18cc3190b360f545dd8dd70d4e341a1eac3e507aa37545c78ceb0f9e220a1eac3e528da1f3c21186a717710c666f68def1732274c6e541b591fe035431681770f9a133429581b51bda37bc5cc859d22de0f2c4a189af24ea372c4538eff19e619f41ea41b582ee18b447f80d50f9a14ac1f681b5063114ae6fe8ba91bfe377c1e585a107ca26bc42f86031106373433e847119f61614a4f44cd8f9a00241f681b511fe03a406a862d02ee16ac2c184cd1bfa2ea46ff8ddf079616841f289af10be180c6e6867d08e24a3c1e344cd8f9a23fc074862d02ee0c646f68def173216748b783cb128626bc93a8dcb114e3bfc679867d018a2344258c09102410c663e694570dde03ec47f80e901aa18b40bb86c70b360c646e28dc7170e1b7c1f28883128651b467192751b72031477f81210cfa4ea4ac84177a8ae140cace84b102ee1fbc4278d551a7235142fb8d2682ef12c4281862d28ae1bbc31294532a661ae42668d5302ee1bbc07d8d551a721f3c361925e899b515c4b7852a8963515c69f850309621894a999457099a05dc2cc8b5d1a5611cc2bc813b0796330405894508a574c349e985f0896313343bf850311fe0354a2b87cd0fde14ac2cc85570af615e42588d2f16c2345c23985f5033a53ec49889a51a8d12c6a2b850311fe03543e687ef0a5616642ab84b11a8a53ec68a457ba8ae140c47f80d50f9a1fbc29585990aae350468784b129f634f22abcd5513b234aa295d4571a721efc2c285030fde1f3447f80d52b3a515c0d18d5509623514a7d8d1500120f8428884710c051336281862d28ae354a258c7810a0623fc06a94570b3a18b42ab84b10a561f343e786251a762d7c69686c3033a15ec266452b8aae12c429585050a0618b4a2b8d531a2a100c4f645f78dde1b0c07d94310631155ea2b8d3e8a07140ca2b85568b33515c69c455783a62d72281d4571a41139e2d387f7092d108e68387cf1a090f8e1e081f707290a8e2ec947a82ef1a243438cb682a3449c8f8817721d905166158c310d0e304a089d2d50b3103d65a186891721031e4df8c1080eb2d244e28b8c800f06941d081a307d6001c44d80eb04420034206804b009e38840b58eab0a060e041aa82a306ca155c2b281a309ce14e41f1400787420fac20680370cfa0ecc1d080f512fa560c14189ad2a1a108c039807500ee001c18f8e20800f560c06380370cfa0ecc1d08283034a15941469521263208340a282a312ea17dc1b280371d323a6c7578e1f0df2054400340f5834e068c07a80370cfa0e84064896519ce258408980370cfa3cd431749678d122b1a4b2c1a3155d0a8e72b82a3001e108a4b0c7f728bd257e006842307660e8401b867d05063dba151ce570546393c7208e29046a38b2187c36f05e21cc4187495784260aea4a5d02d02f644aa4a4c2f1027254f24a0cfb50e3924a630886170e2d245e1e983b906c6257c060876e91fb2f6c9d7406180c20ce48ee476f873a4c421eac0c507aa126a267c3bf080d0f569f69590817b0fc43b780bc80570f543d08729298236b46fa8deb005618b45d9819d0af604ec0df8c23182230bc2cd84730f02133a475c5a113dd00fe01f8ba091d300fcaaf48e3807e378a46dc03f14310aa601f82a887eb00fc1fa4015807e005219cc03f0671018601f806091af00fca9748d5807e4242464c03f27a9230e01f8f18918300fc65e48bf807e3532456c03f175d228601f8dc8913300fc6e74891807e344a447c03f16dd223601f8d5690ff00fc6c14877807e35f2436c03f1b1121a601f8d8a90cf00fc67b4865807e2e9a430c03f1b41213601f8df6908b00fc58b483f807e303a41ac03f1b5120c601f8d92905700fc6c7481b807e3322403c03f1ad5200e01f8d5c900300fc6b947fd807e33fa3f4c03f19dd1f9601f8ce88fc300fc66b47df807e326a3edc03f18c51f6601f8c5a8fa300fc62347b7807e31ba3dac03f18e91ebe01f8ca48f4f00fc5be479d807e2ec23b4c03f17151d9601f8b648ea700fc6534747807e) (ReplayFast.packedGroup 6 0x22403080971cda02d436380dc816b13340308803078a0a140fa80511062005437780b510ee1e9c4a48885126e23e42fa40b5899a018402888310dde146ca9d8931257601848b894fb01ba035418c8860811305a43da83f510ee23943ea4051812e018437783f500c2005437788f900c2025c05a8e6d01ba1b1c00a86ef00a21ffc7034051818a047407280b500c2037426687a7079616041fd93db03e619f4ac881e301a62604223805111ae0e0c04441f380c2025c73686c724ee1332069d3db01d2034c0f1d59101ca1e9c0b481631006011c02881390f6a20ac0438fce81a703140f1886127b603743d3895103e6034c222882a81a741440d490d2816b074c06280970e66047406a8645099a1f741df86ef0d760a3439b93db238e053c2cc8167111e0a6c3a34097938602d2030c015019a0184377809701f6238c16e80d3002a1fe48f382d7058a1f6204bc09700c20fb400a86ef03b1025e030825105b6025a128c0610dde00942bd825f04a21e743b288650ef6223a128c25f0dde01842bd80d30e3a229c128893110024d54446425f80c20b72128c689079209844538931127249cc43581ff04a2545c36e955d13221d4a128c869292e0e4c13887b683ff160405886e483b303b40ec861881a7018437783c1002a273a030c41722e24f6c2d883ed04a207fc06983cf081a01841648ebe80c30fb412885b127b645c40ff80d300c20cd44e186ef1e9e4c741b8820d009a27e20ffc35b0a1e1f2a069c0d304a21bbc33381fe81a7034c9ed917109660c0c1e040d384a225fa030c9c3002a1bbc0309533082a034a030c25127b6270c2d883ed002a1bbc030865505461054a6a8f7b1d7e097c2ba822a84bf45c49ed840b096625ac3bb406184a20cd4165917101ca0fb42d8933727b6270c00a81a30dde0f3c2068f650ef20e1c0af816306b20d3c03387cb04ee260c1cc894d08b60124022880900c1094619a82cb22e2039406a83ed0b624cdc3c28015034650e418183c12a66245c3e6825104be19f429480cd0e3a113477f86c707be24ca12fc3ed079a16c44e193db22e20cd4a1c88e506060f0420682cb266e068c377848504be4bac1b882750a5212dc22643718bf60e6219ac9c305750c0e4e182bb099a45c406a8371066a1c74162830307be223c44684250f6d0c0e34483c904a60b1444184c90eca21c493a854906050dc618083710a51025e377878b012d0b6e3e686ef05ba0b6c4fa437184c2270c1ca83cd0ac61f3416d837113bd158e38e89c322e2035420b88a7126224e4437886b12360aec14fc2d70d121b1c14f87010ac5218e09c81aa84e30b5c138401f8fce007a42fc8cb0e8a2824425c799071120d63ee8dd48f5f4454809818323dd08ee11d8fcd211608b4841423b84763f1c1178fc48477091c11d47a5800255dcaab8ffe8e771e1420c8008843f087c800846f08ca486a35dc3d50d75190e39d8643162a1b1c58681c916a11cee3d281bf03a630143638be4877b1cec1de8b128e4b07240df87af16f62d445bb815710950ef60e98c0283cf0ef40f38db08d63241427186b11fc605fc81b46b182f60654884822d048e444489986111c35065e0cb84e38a6e07241de87ae832f138c0cb817d2269138e8ff817f222d04a62718129202e2b6a274c4e922ee0dfa263c551098d19fe358818b031219fc8b146b18d62065c392437386e631da414c38b0f330f4c3cc47fd865e0bd41c440ef89be03ba3e1d5ad08b207aa27ad3b901c513ce27984f5226d08de482823728f917560e481d3163508de11b81c90ba91ebe3d28b7e8f53190c3d2c1d3037e301a39ec37d06ea35fa39dc1c90e750dce1be837318e10c9e1c483268e7706fc5ba46e58d0e24042fa46df9a721b0c6aa46c19752368c0e18c248d4f05c442d801e877b079c1de8d228d0b1074091465b8b02109a31cc3b30c7117dea56843b10f2258a2a9c5530cb517566d68651120916de2d483a704aa09644409422899b00540664485a2e203941fd84cd130102b605a80150dde1f3428d84850e7a21b447c89df0eaa00544e1953322e24f6c45f87fd01aa053c1ef84c910e6222c05687ae8a371f3400a896f11f1121605a83358f9a277c16d86ef138627ca16dc77f0b620fec3e687a50d7e1e1400a81a30dde115447c8529089a270ca99864f033a0f2c15d83c101aa027c162825307be20dc17782f107720f341ca40b5802a02d416d87cf01990b6e00a82dd0dad02d605a86ef051a009430c820312a21164451828c8407186407683ed002a07663fc820303b2104a146c6ef002a025e3fc86ef012d02d600a86ef005f23c43ff802f012f236c07d9254805f1bbc00a87ff11e20a341fb80ed0bee24fc95182db04aa0acc19a93bf23a600bc92880970ed21a1c45640978dde1ffc47885b724a2074c3438830805f09841ea81ad01fe1bbc23e80c52b22253c3e1851b215648c483a903f00c6025c01785d501690b6e24280150bee16dc34280150b6e1bbc49f92ab01da1ffc478861902321a9c34491e322020b6c09c88028bef00542fb86c08d0b1e9c3428b4a8d831bbc3ff88f124a91a9e0e987e0890b1bbc24288db0af617de2fb86a70d86074c37246a783a603722bdc3f7002a15ea242c0150dde12141f6857b8ff210b2242c4850af51a1639d94bf0f3916de41a81d31159)) (q (ReplayFast.packedGroup 6 0x510c32b89610fee0eec1cf849729820ad42b686bf05722f8c2558b1a857306fc5a58bb91776281c5c7428d812a241ca388e11185612546fa427188b6507a128cbd1195a325424a8caa843b1ecc60e421b843650e45b3421b8406515ca1c8250827f031c1ab820328720fac32b87f7027e150c427863f09121dc42ee9048840723a4093c127018e0fac14695290c320d6c3a041278a52086c10181268437270c47440e1872a0dec20b406991e601a411988a4818f038400a80c7019907660df8c3081c303841f594e728ae30c40df8bb8827f0fac16b40e1a872087409f8581079617c4a2b81d90d7e0384052827118662fdc09c81ab108e24f410d80eb183a0b143618797185619f43fb87128437515ca1c83eb05720adc9bd839f04362f8c4b082c5114e30aa138c1bf043907660ec80e181c204849d4933905b50766138867d2872087409f8581079617c4a2b80a503b203841628797084e24ec5fb881910c50abe0df813917ed09c6a1c821d027e0fac07082c500120abc95983cf04aa0af413842afa872087409f80e1109e0aba16dc13f109e1a5ca1c821d28ae0a2c070c00f01d61c3407042d792c21fdc389839f0e2a183415a88ef0cc90b262c38014858b1f34a479453055f515c2a186970517094409c81bf0bde2f4c6128c1d1816021c22290bd112a3fb20ecc1bf1865031e063821d05160764093828d81da0a3436d834d09f107663c583f103b2049a145c9c3024e087209fc0c7027e0a2c1f88413073e23a4146c3f101da3bdc1aa8740851704fca1c878b043a0524a2b948f0516094409c81bf0d7a2f8c25585ef2aba431a145d457043a50e43c58287837e1d8a135cc970e62319a09fc0c7043a09ac3e69439081605241b4813e84e30ee417d806683ab069c00385ac827f1e2c35e83f1072a0754201813f0ebe2132135c0c7043a097ea2b840b0f9a50e41b483f104be06fc610425fa8ae1e2c35e8149027e09460df8bf6827f04ec398813f29863adc75a81bf05de4c6c2f7421d8a5208743fb87cd0be250e40d8424b878a0a1a0d8d457166a2eec5b38b1b17660f141f3824b1732525c4a192750f2a2e8c4278ba902ae06c406a811d018a4e7c4c88b4a84972e3c343857d0516109a10ed43916ce50e4a478543169600040fb8b348233108404840e1818e50e4a6c80eb04a1031e1f880c7012a4d5c1ce839f06c20384a2e814f01aa046429487cd0fee1fbc5d98bbb163606c45cc41198232031c9ab839f01c2025410e87f7288108760639357073e0384093c1bf072d046606387c926ae0eec1e883f1073a0d841cf80e128ba046404a814f01aa049c0df8095183a08741cb87ef186508765f180950f9a1a244538931127249cc4359497072609c45e941278f9a37b409381b11861049e06687ef1c2904660639357073e517406a83f1073a0d840a780e107a202543e6943902321fdc3f78d75024e2fe46bd8d69036306c4a5a4127a872031c9ab839f01c22fdca1c809502321fdc6ba87ef018e4d5c1cf945d01aa0fc41ce8361029e1f240938cc7199a06c42614127a872025408c87f71aea1fbc0639357073e517406a83f1073a1f344538931109249cca1b8d78823350e41ca40c7818e0252086c26b2909031e1f8943926ae0e741e883cf06be0d8410e82af018e046420b8305069a0004093810d03ee06fc3b24119860a1fdc3f7811925464b5449f89130e9606446258c67195e32a459a8689051907fe6ba81f71a05031ea1c83f126ae0e741af82af079e0c141e883bb0f9a1afc12f82c90fee1fbc0ff80c71226092a063d35707a20f3c16487f728ae0b1406381bf00e90b162e98d050d1637520ffc1ff058a0b5cac78c8685af1a243438c3e858b374c624868d195507fea2b81ff1ba632b465589fd17a107fea2b81ff16963134627865b177d07fea2b82c505ae2f545848bc903fe2f2a16bd4e3128622cc93a82d71dfe39fc59542d7990e2cdc2bb8c8e858b2ce46448cb303fe3242125c2c505ae455c125917e85af091411e91da85934d5c1e7943907e20e741af82af060a0a7e14f8416858b470c900824122cd0a7e1f1800085370fc4a4c428d82720c1a12fc7070d7109461f88366840300bc38741fb8f061cea0fac60b03f507ce2c584d916c5078e09c813d1745066621c8f03092106160e985e883072bc40e88b8e82d3488c924845f2421037606e8169220a060c7f54169830a06647eb40dda212458c0c08ff081a747a48f68461202500763d092b7003a1eea056c13b100d025e00a81ca80a31e043bf86d6805f01840178097002a02b48b88050815b02d403087a7016a018406e80ad01aa018404b80b51cda133401787e1114e24c449c886f10d6246c14f87b4816b074c294408983a62d2a028c6ef0ffe23c447180fb0b3900be03080150dde00bc266809700a2022405a88c300c223543228f3f0fba0efc203868703a61da205ac08907f6014404b84cd00c200540d186ef016a0f4c17a8200816b074c3ee83bf1e7e1ccc3b48765059e0f6c3438379080d02260448061002a1bbc56b8051002a1bbc4a680970eb1022603080511062022405287a7016a13342be80610dde146c37280dc816b018404b8e6d10ee239405a82130f6902d603084cd00a220c434380970dde0fd48c64089899a018402888310d0e025c73686ef050a) (ReplayFast.packedGroup 6 0x13b2056c207015a23d434a42a38592161c12e429d83a62e8a14dc61726690a3e222820683b7098c0ed428d8fee06c20acc15915f90a2e35e836504d64382143cb05160e1f4c575421f8e7a0dca043c087040d049e10f820681db24a4a07402581da047ca2b8287024e00941848618850f515c05a427184723c840f5c1eb040d09769b581ca84b710a4103424b9eee13b2104c6a90e2d081e103852b1b21081e1048aed040e51f46e184a70fee0fb4a958625122a279c2168b871b8a36e467185831ac251646dd420983a22e1a0c2c5a90309081e1ea947c830b1fbc24b40ad9fa6438c23690ec807f00fc056876482a7449c88c845f223904de0c28ab0824b054c1798137096a0492030c49d00c21caa101c3cd08fd07fe39c872703ee1fa20f0c1c503c207445d141e18e6207660e88bb8838b35b40e28d671ada2d9c09d8d7703b21e3c0f08579067206fc3b183d9122a358c66580b10356210c45e84871ac107665b3828703b207846bb8d6d0af20ce41ec89151ac6332c125831716ce24ec09d80b1299d07860ec81ff03c21d8a0ecc1d916cd07fe6ba8339036a2d9c0e88ae483c306fc5b341d983a61a8a0e2c6a303b21cc40e241d983a62d9a0e2c1d3177106be6ba8e0f0e6237d20b4c1d3038902d605a81c482cb4f6c0399170822f07844464097819a025c08b9304828716bc0748164822f1cac08b80cd028600540e583d103a24b3c4224143899a1f0208bc7f3019903c606e83eb29ce06c43fb81210fde1f34063811d01aa03ac9d481fe81bb1f2412a81b10fde1fdc1f594e7018e16441c380dd12f61e2433189e281bb0fac063825503621fbc3fb85910f92030ca73838701e2165c4bd81471136031419b928b28d605e471089aa818706c43e680c707d6030c12a87c900120e1c07885971136167a061d45728fa213c0d7893503621fdc1f580c3073e103406e81af0cce16e442780c728ae1fbc3ba825b076a0ecc3e68117023a16b40219081056e24fc0a1816901be50ac3ae81d5837e2f4a0a1d34b0e41045e33382ab054e213c3ba825d075a515c325811711360e1c17c81430051045e427816d0eea405ca4e84df022e05a20d7c0dd109e031ca2b816d01860eb40d8811f02421a5c0d781eb09be013ca4e889a835f1fdc33340dd909e06c43fb945701ba1a5ca3e8667043d03762638583109e031ca2b81b10fde0fac061839f081a096c12e87f729ce24240b68387040e405c44d80270b5a188c037866708661ad4a3e8775035e0a3c06e81d5234648bc916911f06820baa0eac4f30eba2f3206ec775244e44cc28e925b214a30642228c9e8187213c06e83eb28ae031c0b680c3202e076209fce1128d23632061c0c303aa06c43f787f7018e0fac2c8813f132a082209fc0c701860faca7381b10fee1fbc3e6813f023a03540ffc28d00021ae41ae413f909e031ca2b80c307d606c43fb957f28ce1aac08a889b009e09c2061c0c703621fbc427877501ba1fdc1f594e728ae04fc17c816d202e07fc06181ef11364eec08f41ff8b0604849dd8203078e126440482a3058504fe0d880dd0fee0faca7381ff02424eec09f8013012107fe06e81b10fee0faca7380c303fe226c09f811e83ff213c063945702da03741f581d9a93a0e744b4413fa776080c0f783c713a2202208bc84f027d037606e83eb2776225206ec117024206c406e811f0f9a002407581ef07d6216420584df109e1aaca2b892503b104fe06f81bf184a04fc14e8bfa81bb045c08f80eb024207bc095814100960fac127858303621fbc3fb87cd29ce031ca5b85530aba20cc42c840b01ba4e144e884e481bb213c33380dd03fe1bcc47b82cd1962319c638877b193d07fe0ff8ca8822f0fac145829b01d64eec08b429b85162254090428d9a0633ac6798cd313b2341a145c3eb018e012cabf80d101ce519a135c26b195d09c633381d884374b5c96c41e383c6332a101c0490d5d06c61f580c71379051661987cf186104fe5ff8c250ef630ca063c3eb2872031c101945729ce086c09f87cd291e0254209835706b20d441cf83a107460ad4159829b0c7e06c40a285590a9e169c2f3827104be1aac48c85c50516052426f88950cca0762145c7cd0262226c29e84ed0cca10d45ee8716828b0acc15a87cd28ae125c33b81450b86160c35e81e321e209a63b181bf043b1d345dc41d983d651f20d8c203027e031c3b687cd0bd505160a484db28a904fe10180c7027e1db43f785ea827f080c1f594e728ae06c40ec80c7040606c4a2b8755027e08740a2425f8bba568210ec1bf036104fe10d81b10786031c10194570eaa04fc146836904be523c0df83dc827f080ca2b80c70eaa0874498927304d2241c09f8cb118f62f4a134ce1118f630aa10ec2030362515c77f867d2882080c0d8821d28ae031ca1c83eb0cae25843fb87170a860e7c2e2829b04d20a2a0d8c21b04060faca739457018e1d545dc8b1b177631ec4a192750f2a2e8c0d88bb3120e04fc59a41b184060faca738bb928721bbc0d8421d8436080c1f594e7018e1d5410e82b917722eec63d894324ea1e544278ba2857306fc10ec2b90406515c063875516360516619821d07d6080ca73945718621bbc4538eff17c619f41b68144843b515c498927304390ae610185a704360faca739457018e1d54427828d06ae)))) (q (q (q (ReplayFast.packedGroup 6 0x11c3b74383809e07aa1bed00b05f2471a07bc0f901ee01ccace437b80460d042774379801e503a1b9c935098a047a1b6c31506d90dc681692450606487a0cac19502fe3f921b6c08720710dae676916b1da64ae21b3c25307810d8609c874686bf024c7e1435d960a2bc45588afb28b22b4218ccc25037e2ea2100c6ef0cce0a3c18c921a812f0054100809686b71a341e04351879619621a7c1a11b3d0cde394927904d50cd66fc8315193d0cce1958325864a2c02195c345065607045d9432b868a0c540e08b34864b0c5456241cd96122a8c0e68b268643070472e4319862a241218bc33d0f25097e12f9048840f11ac10343158ca2081a184c46d040d0c1e2348206810b021410343058a62081a181c467040d0be6232820685ef118c10342f388c2081a177c45f040d0b9e22e820685bb11bc10342c5858a47c20a0c1410f710b5e1da8638859f164c3dc42058afa0812164d40d08450af6281802e85731c142b942b5a7360052158c611266906d60da802e82ef05dc01742ad92e20052149cdd70fa63752124c37d190907c60b981892229079e49a93c505b50756127951a834314d41034107a136041c814419984ce181414982e710fa21ec3f186e90341065e12a83cf07d60ee2075c0eb1601020e041820682a71c443798b00828f07aca1087148233068c2ff40eb83e2266c3638ae081cf01b408c40d380da4b1c481816a80cb226c15b402b8d8a2e7200bc0eb01a60054a4094ef01f603ac00b884f01ce00ac103866700ca05dc12481e68263019c20e811c81d7005400b87f5032e539c46581d4802f0b2400a80170fea1714a60853c80cb0ef448286430e4a473c16585d517c9005e00b801505924dbc032401781ce0054a77801729020b241eb819901d604c407d8025028e030402381410239051e127820701221f0c0a3807102a605cc323424f8026006c0484131802a5204a77802b049e034c098817703cf49148e582cf03cd093e015820704931944111cb3503a631da098c0fb09c64912069c0250b6900ae07380d3002a520416481310f520ff43fa819729ce00ac0eac3e9070d04c600a862d055504a6033822281a7039c06980eb802a520433340e7802e005473784f50959034e00a884f002e520416483d70f06039c3fa80eb0cde1ab409485b9040e24d409881d52696034c00a82c907ae19bc3fa80170492151c023885e849309f4425832c83ab18e44c984ec826300542dc867d006e1e0c26a84db0ade113c095c0a1023904a616480152902039c3fa812881d7005442782c90e8a0ae40758129a6de1ea2075d3b909c2081c49a864681cf0054427801729020b241eb87a10b8a232c9dc84e1040e24d4069c2b90c8d019600a85c50fea16d200fc98b0aae1b7a00bc065002e0054a4082d6802f005c08f401d8c9218f40f540179352005c00f80eb01ce005406e802500ca009c2ca801d070a0ec4175816d0a2a02de0698206803b007c07580e7004e165400b801d057a00541eb80dd04aa009403284ad05921e0c1b1836b056204a405b816d07120c9c127832a8253007c2ca812901ce09540128065095a0054a4083d70bb6178c34e837f05063a54098816d0cc20ad200bc01d0252007c07582bd01ce09540128065095a005416483d70f0605242c9836b004e005cab7856b08f619cc1bf813105050076094801f01d60af400a83d701ba095401282c90b721e8409080c100ce007448582ad0492241200ec3d7074a0bdc00e4129803e005403294810a721a5c02dc66703d5007e03284ad002a5204164878300b614e426281eb0e464a9432f85e3025618dc00f8128825701cc13985ab01ca06cc090847b251e019a094c01500b6081c03281290062138434a8173030e3f72094c2c900ca07ac391801500b6520432f85e3095a1e0c09582bd025216ac07281b9024211ec1d2806709b65272095c015290203a409440e38a6e055c429405b80b602ec090405b81c6017c02d80fd1e1201dc095824903a904a607d812882570b2403281eb002a52041eb80310cde1e8474187e70253138c4a540e380ca12b400a82c907ae1e0c0d1862d0b56039407481210b86019c060833301c604a41d281b305ba19bc13e856f02560cbc1c282eb876210fa16ec2c907ae1e0c3cd82830c3a04c42b5871f02561d3c127c321043e10fa098c56108f604c419293f68253068c00a890b025a20e2071c3a713424a3a032c06505d61374094406581c6065c032811e832f00543fa809480cb0194094c12105920f5c062844080cb0054164936f00ca164c032801501c61e44164936f125652041eb81210326093c094889b01f6065a032c01501c60b249b783d7263205044278193076e01943d7414181820502071c0e302410506491805e81c70b2416e80e307ae110406082eb002a00c408f84c709d20bbc44d859502820e12177c11f05ba0f5c17580e301820b2400a84c709d2093c337827d26de1e84018801529021f9c07d86b085d70b241eb866f0cfa00dc3d080e3002a16e409080bb088213442b742dd85920f5c16e84dd2956110409042dd85920f5c09080c508821d141c580150fea171216dc315040d0b5e103866706290b168df86f523e90b0e8f886fd237d092639f895304910ae66ba8139176507560ea8b34856b14540f542ab9766074c6d642a78976) (ReplayFast.packedGroup 6 0x25c2948581079606743bf87b70e721f6c15487d10ea60d8412986cd06de089c41b830d107a09943d8403fa6d6072c05a802f0e56005401f8755054a1fb44ef403f817600fc04d807f26d6072c01283df057502ee03080e0807f029c030936b039614a40ce8015004a053c9ed803f0f6e1f6439c87db0fbe1f440878752807f02d40a78ef701aa4f6c9b581cb00c2029c2a1801500a2026c01f80bb10361fa443381df0d9502ee15f85f304a607dc3b981fe81374dac0e58061014e150c00a809a80ff4dac0e58061014e150c00a807f0137045c000407f8176026c03f40bb814e0184294819d26d6072c00a81ad012e1dfc01287b70fb21f6c25087d0814f01840b480b48137026c01f888b128a018400a936b039602d402883ed005e1cac0b48543137a0e1c3e687ed227e25040fb403fa6d600fc0e5409ba6d6072c012895680ff018400a936b039600941a48347014e084c1544061882e4dac0e580b524de00bc395842f002a01441f6858d0346018403f82570136111c0f68775054a02ec13a825d065209bc7fb8229200d09be030936b039602d42c6809b088e024205dc4470961026e03f83b5075a018405a83ed26d6072c216802f0e560f3400a80510b1a068c38586a904f22684090809b03361a3c1eb853f0a8216bc269409ba6d6072c03f806104f2048405a808f8b1a024203fc061016a0fb49b581cb085a49bc1e6801500a200bc395858d03460c6c4d5828104ba1c2c06080bb00fe0d8a030c01526d6072c05a805100c2026c39f4061816a4dac0e5858d27e24dac0e580b501360fb4216802f0e56005402880610e161d7203fc08f0886227a030c07f26d6072c08e80e50136097405a83ed079a0054028858d034609bc030809f9d1646a2030c09f00c109be34d83630aaa23b2030d36b039606b404b8061053d027e9b581cb035a0d6c04b407fa6d6072c017872b023a009476f809f0bb6178c33a86650e21018605a83ed26d6072c21687cd005e1cac2178025035a01fc39a80610db9026e9b581cb016a49bc1f6802503460c6c04d811d02423b7c2ed942a81374dac0e580251da63c8404d846484bb02d49b581cb002a014412e807b0c9e0584137873e853f1fa434688a084df4dac0e5841d0a52045402290d50352414a12ec0b526d6072c017872b085e00543ba82a523a107a616383be83570cec0cdc049058105a600a83ed070e4a720b1c7ed137905160a28c2a82734deca8385c882670b74805412588ae083c67540cd92220022058cf911f2a0b7471d40af816202bc58083cb037e072c3fb8af10afe2aec57383ed122a10b40548ae502720d740d59453107a13ac57e40b1816206fc55d40b1839602bc58087f708960f2c578857f2b3a2454a7d8095029e2b4457e836901622b94562813903560c14043819b108102be5788af707961f3c73f8939123622f449892bb0d0e15fc23986c30b4252a437f82ef0949029e44882f1099501fe41f801510fd01867da894710ea1b343f287610e8501460128500807f009415d4015802a02d4030825c802b097405a8025002a50e415d94fb0a5200fc09984cd072a014409c80cd00fe0f2c0ce8ddb07ca25044a1894724ea07a440b866b1dfe1cb439788990e3a213423980af014e1a043668125131104ce012802f0e561f34a998311053d00fea7d802f0e5650e401282bb082e106c01f852909fa0d340728169083a058c17d949d0266225409080a5099a16041e587b110860f041378394819b16043d880cd107905a600981ef09fe10d40228626819b49cc4a0807e807f00fc395802f04b900fe0b480cd0f1653ec01f41698a5250e40b440cd819a03fc41783f3073d03360e582ad019900fe19c853b05be00fa1c1c383024111a61f7842c81eb03d46754467871610ca0fbc6cb0ea607dc400441189261042232c7110de61caa230d20b24860bbc90e442b885640b21e1c4651ffd0dfe23091c481ef0f0c90940a18b0a03dc0508099093d06ee47f917103760dfc3fd437b8c661c6c1bd42f385e6481c80c82f924050bce233820705e64862233d02105ce409a22ec45d241511968ce82f3234110ae215920c88c7118c8108fff26c640b2231c2f3085601748d04461a0160bcc8e3445f8bb20b5222ed21d05e640aa22dd12902f640aa226c1c91b6511160e98b888883074c5cc443f8ffa0e2a219d1e920260c248f8442b85e6487a1dfc3bf0fa61b42214d10b1fc208b48894427a44240bc179920e884b0c248174423861240aa0e1c1c3169510563cd943c83e71814305920a80830004a4380412031070e5f181c319b505260f981490d464382203d43103d50b26775895101a109b64ed842b1b2903d67ce905a80eb01d45a5868b01e9078ea06803d03c6020c090889c83c700f478184390c3e0004815852f04da0b240f143fba482484c103903287f30e6c9784293852636521facc21037e07245bc43e78b82074c30340bd817a03f21f1c63b05a90f76a52866487b7503401e812087af0b6c9d4875c87ab47c41e8d1e905de47b21e4c69f071900fe35e803f029243e21e1d03305e64892034c06911a623321d8c16d1dd60fb40da85ab1df50e8e1cd93e4873f2adc066428b82920a2a1cec305051e408a128c2511ae90e6684c909b05ee425a1cbd21124460bcc818439387f21b8441143858086)) (q (ReplayFast.packedGroup 6 0x124c87641b780d6225201cc2950071068633e8037001204740db80a503421a84296844f0ad612bc1de86c10b663c943bf857d08e60a3c2cd8f7927cd068629e8009034201bc16341a184fa1d74482419382a2025c3858131053e072c3e68009012607ac0c9809702c3089c2ff415da076109480e4151812e089c098829f27d2085c78188b1092213742ff81b902a20fcc76682ea82a305740dc40bb8002050412080bb05da21f497089f7103e418205dc14102c21bd405d407d802e084c06e807c827300040f5811d0bae04e20a0d1c705de471209fc13f05de471c87386d320c904fe83091c50da6438a088c111156104ae911924905de484204bc66702620a7c04b81a103961f340048093025504e6904921b2396469c375909a825707ac9f48f03124e388408dc4d1002211ea04bc1a102620a7c0e587cd0012124424381eb0252025c457828127ea04c404b828103960a7c3e68009025222bc24381a1092207ac0b4812b023a06dc09c8213043a4b5435c937b00ce09f4037811a827706fc29b8c21068a04ec87d411b8eba0a5c08d413987ea0ef412d90e302e64462095c131012e0a044ac81cb053e1f340048129115e121c0d0849103d601ac08a812b004e11d40238151087e0e2c3cf83d30d7104ae24381a1092207ac03580110121025e09881290cfa00dc14f87cd00120a8404b4129889e04ac9544097890e0684098849103d605a414f81cb02521ae404b821d0f361e7c96a81391e4a1ea410086c08273048c0dc83a507e61dd429e82a7083a011c3478163087e087c09f91f88253005c094834327b61fea094c0170272121c0d08131092207ac14f81cb0f9a002429e8151058e4ea408e876f01aa527409483bb081616cc79287a9077a1b0473f84730b360a3c9694129828204a2163c67d006e113c48f80668273121c0d0849103d605a400d800f00d601bc20d811d1da655fc3ae8905042604e496a829718b906862368131053e072c3e6800903260b1c0d08452858f1f34004813103960a7c0c98281058e006403892a90a1a538471042c7a5b206864a6821d0bfd064e0d18123037201dc26283f726a614320b0d20d0dea4712098c1930262089c10e894d0cce058400582da82c304c41138667034104c60b086670262064c0f8c09305b506860c980a082c304c404981f08263064c163870b04de07c4050807103ce0f7c16a8373277e513435082a50a4604c41fa81a1077904c60b094fb27ea04c41c48047130a19fc10f828a858f064c0b4848705aa02820c9c2170c2e1734458819303e20b1c190c21d081624b435c42c7916207c47818275058e0f7c20a41f18e1607c20c9d43b1162064a0ebc083064907360e681d7064107c609382db03ce3c0a0a8c15103e2124e87382ef21c512460cd892686533fa419489211fed122691c91c9213223848d244878e16199a21cc7c5087200f421d85d90abe049a0d0c25b0342481a046c34f071a023404982f2811b0a942438127007a09d404644878f8a0b7c23fc2270ccd0d3e182828f2431028623f80a0853b068414e834e83cf0b043b381e68383070429b432186422f12242c367007912062f08b00866717fc161833283af075c5594125850a049223fc47f24120b9c90d447f81420bdc1839202834f06740d3929488f74aa42b54475868603c402f41c384ce070a237d245247a0bdc90f446d82d20b52050d20724320bbc91c4015814200520ddc1bb00290e4e1c9801486d70dac00a446b8ca600521d8c3b100290cde19b8014851b0a3400a446589ce0052069c0d30029115e8b58014830b061400a40dd81ba0052078c0f10029030e0618014888f18b400a44438d4e0052217d4c10029106e3428014882f197400a43e58b6e00521efc4c700290f662a9801487af17ac00a43cb890200521e0c7bf00290ed65018014873f233c00a4395922a00521bac3d900290dbe32b801486cf52dc00a43638d9200521b0c8a900290d762f8801486b711d400a434d8c4a00521a4c49700290d1ea4980148687567400a40318062005219dd4e700290ce647f80148637499400a431193ce0052186d4d700290bee412801485e3534c00a42dfa8a60052163d39700290b16a0d80148247048c00a42c3920e0052160c84f00290afe9b7801485774c3400a42a9a5720052152c5a700290a7e2dc8014850314e400a42758b060052137c7f1002909763f5801484af16a400a42538b560052113c7f7002908763fa801484271fbc00a41ff8b8a00520fbc5c3002907b62df801483bf16f400a41cb8b7600520cec585002905a620080171299058e1db838b0589045e10f838902270b0c8fd410f8dce52b2070d09d24864874251891d249902d684691c72396128c05a40bb85de487a05ac91d239d029e00a85850c6e044a04dc3032061025ea77801480eb01d40e8862e80ff08740e2407b802a00243e6883a80c3446488e82ef224d0146894817321dd00fe1e6832e805f14cc389401591d24dac0e5802f0e56005405a83ed02c64dac0e58061014e150c012803f09961f644c888c0807f0054464807f0136084c03080a706ea00fc178881b057e4dac0e580b5002a01448c3403fa6d6072c05a803f00f6053c05381ad012e14a41e5819d0efe0d0c4448367100901fe00a88c9016a00fc32780d5014e01849b581cb035a) (ReplayFast.packedGroup 6 0x12421e8111126a046411380c3127e11bc37989b7037e14da098c0a1025e10e413a82bf026104be09783c1026304441828318825f037c08889352432046406f8111025e045406280a10b9a07fc1e080e507fa089c91c811901be044449a839901fe472491d86f91cc646944a7800104ce33c41a78cf8825f037c05080490a8d04961c5880d0711046609281190ccd049606f80a1009242048a08667024a0adc088892f025e037c05091410cce048c1e081110d8104be182834f05b234e2094cd1b03922faa092c11503fe1c2c1b14123844e07fa08cc70903fd044606f80a1054a0b042424103a48240cc17c922481cf069425d872081bf02840ff812101b2039c09380df0dde1c240819027014218442e680ff239248ec91e85cf234a08cc9a0826704720002081c1ff01be089c09080a1033603640738127220e031415f85cd06fa040c000811105f2070c815411183864872081c0a104720482074c0e52041037e050812101b2039c333812681b309d40ce940c8143036433380a102220b6a050c0a105b6037c06c91c9213248e408a942103fe105c91e801f0dea083c6e940df81be03a408192070b460284005821101aa122437488fb239248e411a86290bfa1904ae0923c8207035408f81030232062c871411982060444173818b0862439a088c10303160462081c0450222040c0504111886205fcacd911905ce4472074c0d501d20444091919d060e0b9c8d384312341048e8ce82071ffd0446088811e8233438c18390ec822345a484040e9912e028406fc0d90ccd02ce0ed826301661c5206cc0df07b207fc3858457044e03a413a81e705820afc17986c1060a0362074c1ff0e16089c14e80d907c60bca06fc0a101be039e0f682a506e5037e0ff82db014201c40ce801f03b503661ec845703fe089c1ef843101b20494a3c811c81b3010c1278459083611ac792834f0d8102b61d083b303f20a0cabf403183fe0b7c1eb80d901ce0cec1f48775006213844658097015a0dcc18c885701d2037c088828f1b0a37ba088c2af2165039e16f809706320b7c04b80e7183a039c0df8b9881d30b7c04b80d9015a44ba073c2df012e03640568373051e039c0ab911c81cf0a3c16f809701b202b41eb83731866039c0a280e90eea215c5ff875b224103a606c82df012e112c1f48bf706de150c5e9899117c5039e16f809701b202b41b9912310ae05ec0b9844b204a075487540d985be036404b85c081cb1b041478f2481b3025c2ea40ad836209cc073811e812f094c0ff81f704ea14f203ec3b708cd017625d853c80b7004c4f0401f8f9a002433e813103960a7c04b80b3003e249c02d8169090e00dc85381eb025215ac288812f01b1016e04b81312b5a007c04b93290166249c02d4057878610ac231805d2031007e05980970262015c109821d0d72253433390a700fa024c0f582170c2e173419081790f92007c1b8407d812e04c40598057043a253485386670d7209841fe80ff092202b406e80c100fa011cac980bb817600043ae80e9241241a417291ca815b02cc04b80ad0261015e05980970262039402b80ad82d2121c853838280af039405980970262015ca1d95ad00b5015e072800f0166025c098829f03961f34004811100ae04640f584330a2a062405641198f9a002409881cb053e04640088f0309a211ea02bc119002617fc0918057001e004c10b81eb214e1454a0584011c6e0fcc13b405780ae3c0c30b84dd09a20a042b589510ce620a435b41238b9a033c13c81eb0a2a502c2b8838a822302cc333410583123f4a072c0b30cce025c09895ad0086011445880b3012e04c40e587cd00120394140842112a2041409f914520d204448e541058cfa00dc0228047053e05a401287590252134c155816305ea1e6497b868e81d3469c8e582952489039633e8037002214f495485108167025c09881cb0cfa1f34004870b006e039405982810a223c0c0f581292652004495440b381ca19f401b870704de09743858227012e04c414f81cb0f9a002407481eb0236048c05980d9025e04a42b540d981a6107406c40b38a7a056c33e80370012004c2108951008e034c094802501aa134c196879906d202cc0e98db3067a3bfa059c02516962e040598b9b16be23ac5de40b3820a02cc2228b2b172607a45a940b38afa107c05984ce824707ac091815ba2ea26c40228150824707ac036867d006e00242da8129024615ac0a88e8e824707ac023812282a30fcc0af84a8824707ac210804307160edc012812303a6088c5b38b9917760ddc5ae412381fe36cc5c0905d04da02ea08dc22726e204da074c1310a7a19f401b829f03961f34004811b124d039604b95ad0261025e0c98097044e09bc3e6813103960a7c385825d0e0e05440d0815b05d607ac14080090b82009409181b901d253ec09480e5074a0e6c457802727ea011ca728389043e0c9c115828a82b70bac00481c903a6056c17680110042106c58d415b839207ac140867d006e01ac0378143056e04a4610856b0a1212f4325815b157a471412d8c0d049206dc60b83bf17cd0bb60f58009025222bc0138045058d0bae33e8037001204a428641b7889a30520d0c19302a2025c38581a106e607aa0d0c19306e61f34098829f012e072c113870b04de05440c981a1036e0b1e03081730403))) (q (q (ReplayFast.packedGroup 6 0x22612995048103492c91283032065016e055835e80b3021c028c083158900ce12985fe805b0e2410f83d4802704bc016807b0026047402c85210502031402b8051023a047c021824f01a6106c048806f006200cc48e8f21056e000448286c101ca471c55e822902ae443a019c11d023e010c12780d308360144048806f00660462028c11d023e010c12780d3083600c410980c3044e03ec333806100a2038c92240598026047408f8043049e0a04069841b012201bc01680c500620ebc1d483a1076615a401b82b306d619f400093e32af61374044832f087e084c113866701f64c8437980511aea42d41858eda802700b400981a50ad200dc110867d2af60f1c020c0731c41004e016807b00ae00c407f801307fa084c10e80c3044e03ec333805b0242159c0cd8045008e1a6c02f82a910120d0c1f6847729424a741308f650175004e009802d00f6015c14080410cce016c090856700d6066c022811900b2074c5d981bd05c205dc48240598446199c085817300b208dc072816b223d016e09781150a4207aa02ccdad05960af2020c013005a015c01887cd025e09d417d82b50082045403585670b1222540cd867d0e161aa440487290b6a009408c80a31b660d4418b404180f600b409781210a42015c0168121018a09c409782b504ea0bec377803108fa0a040f5870b123a0102009c057006201ec016847d025e0a0413a8013049e12ec2b3856b018a09c4073848f03d6199c48e86ef05f60ad4020c25f072e03840f5800106fe010421581e503e6099c315819f25ea1c6438d890d084e204430792af0e95015e1408372805b0a041b9802c8097047c08e807127e100b60168667015a07ac018801f02321184025845900c205f4140824f083601448f8817321da159c08a80912afe098409c831f03a9014619a81570689012e007805b0086011402380010a8a2d2c3419144805b00c400f8227005a048408e8567008e01ac02d85451696074c66d402d8062089c0568281005a04640f5824f0086024422c806f083600ce094890501ca08d490d402d806609d417d8031044e02b400f807b025e0a0448e825f011e0c04028800f005a010c025804d01c20dfc21583970002099c315866d03ca07cc0fe88510bf21c6c21384d3026a3882028c031003e02b4113808f025e00cc48e828104ea0bec12f864d0dde1f3429380570c263c8433282610c4218f4040824f022a024422c8065052e016420d805101d204a404e80b51e49027603d80ff013a169425782310ad60ea40928f52825303948d040e981ca487a04ec0ff013a21ec0bc82e8813b1ba448782190d9e14140944081825e01ec07f828104ea047c070837f08560f0c0408e3b01d2134c26d82a70839015e1808031123a02b400f800103e6027408f80e106fe010404c826703fa0344428926d0dd2561439f8056813b00c400f807b025e0a040488f732afe134c1508ffa806700c411380ad003e05fc019808f811e54741c583b7027e04540219081000247a48f99197212a18c48f6403384ea05fc018809d0ac202b400f812f030e003c02d824b00664eba0c3c031013a158400f827501a2061c16b926a830f027430980330cc905fe018801f104e1c42056c031003e066c2b3821700f609d409784d1087a176c056840f0ad5051608493831fde1c5a084c715110e1c4a047c38b076e02da044c12f011e042421a84df09a2137403d856704721c84062832d006e0edc74f8f2f1ebe3b9c044830b04ce330a047c435025e134455a80c300f61c840d38519011e0482084c10903f610d426887210acd042626f84dd075e0e8401b810926320edc0a28ee71d3e4e247af402180220064010809109fd022600083fd07163d4c018829f00f619ec140808923e206441b983d10336137426f810f23ee0b4c61b40898e160b4c04440a383a6028a0bcc1d303922c320bac8b90c7a0f720b1c19b281d057e37b86fb2395056e8e686fd24850516377866707160edc8df86f923e105060c390ec820b0414809413f87160edc8df40e1828240ac17c923b01c2117409f8601030e43ba0a0c0e1243904fe070902b24860c0c90e40e1827e03842119242827f4f3422d40e181c2490ca0080e1242a4f3409f40e1a056482c0a0814501c2137c87781752b5a44a20a2c51508b5050616e923a81c34b6c22985d906f1014602884df05020384230893508b5038602884df050203849e2845c827f446c0bd901a81c301440228281125e193413a9129243a199c0498091049e0bec018806b0836097c070909d1832493a095c1d116e1042e0438fd30092011c87680010482050205fc38b076e436204dc12b017e48fc04d8049027e52b4927803d08fa4fb4924800102164e2c850410ba17e46b411791d102161be40cc413f89be43cc04d817300921164897409ba492026c911405580aa078a097c29f006102fe05f812f24920bdc911412f817e04bc05f8527014201c43a89409031643f418390e4825f492416e9030817f02fc09f812e817f04fc818852701420c1404182f9031e081c57e90e9240a0d6c05f413f8a4e04c60508092825f4f340ca41198282472a088c667006202840f580d9085e14f206fc3031fa5028609880a1025e10e413a82bf01be044449a811901ca486208cc0a1025e10e413a81ed04ae07fc15f80df1162) (ReplayFast.packedGroup 6 0x6c0a9808501b5006e9df80830036187c3d2401b84c6003c00d885b054a4efc0418069281e009c97382810161032e04180090a7a4fb4407850c818b469c11980da8167023412680da811b041c8e5408380e21a4a006c1a5001a07bc4af405982f63ffc1a28341037e2dc2005c00b1ba6042c333810d019a0d1c35c400b80b2040408587cd01062bc4049800b0c764b7419880ca8017038c320800a8107048c018808d0a7a0b5422880b280b3040408587cd0106048c14680310a7a1eb421782a50aa2023433880e300b24eda046c05b0572005e0849533002d016e146805b005e18dc502408382162bc404180930f9a03bc046902100121eb40f580c50e2640b430684a30cca3f2c3508395000d03163e681010216024c578808301de023400487ad03d623f481780c501c21e346ea410182161f3415d83ef0db203bc0888af100160234004853d137626f2005c00b2842098c065c0cb0201044609182c3006214f445589bb09f5042e149810b0f9a0ef404bc39f012d04366eb87cf1ba9042e6e988351b29041e09991c8820b30ec21484f7207a46dc116918081eb31dc3eb8cb081e302a483b40eb96ba2e3c5dc82d11775015614c8bba805700ac0e080ea805726dc02a802b16a903be2208d9b01de2e640e881bf15ee307415692cf00620d34a998ded079a37646e58cf328b2359a077c2270882366a076c4bd097214f202ec4bf00b903a629e80a081cf0a1408680f481cb09ac1b290f0805330ec01482dd0851038e1138714813b035c11d405380a605cc04e40df847e402c12391ca813b02747ee40dd82fa10ca04ec09d223903360af815a818b18dc1a940bf87e605440dc40af838e07449848615162501e6066850c80533f7c7ed83071fc1009e23b84790052114401340558d861b1c5b04051802e541201fc0ab160d005e003834701ba047400b86131da611fc33386650bc600ba00bc007023e04740628043002e0f3c01f847f0062104c04888fd29c20fa47668386807f0f3c161840d15861834028401984d20712003c019031a006400383470cce089c502802e8033001c07c8019013203f402a8637007e199c02dc2270e2500fe0628017079e09f40b48123044e104c00483a511fa538401f4055818a0f3c02a805b112602bc0b44055818a015402dc3a706de199a02ac055002e0f3c449867d0c1a00dc359802905860bf41c34055879e0964449869924e1001e00c83cf01ba0fac003825526be0154949952080ab09541f594af252626aa00cc01901ba1ee44bd895a803303e402f851902420064048405182d21982027c05100b222dc06c85150012013c077805302ce034c9f68055039a080c1b24055a7da0152028c08701a6014202ad02900021e9412283552025014e87680df21cd013e02780d300b222dc00480d90a2a014c21782a3033a03bc21d93a70a3e02040c18055050e0fb44de40558106016c02a8fd280a7036428582a500f6013c0698059116e00249f68053087621e4a56940f034e03cc03c80ef065a02fc16180e325220ccc08340e381a6016400493ed076a0394077832c80f3072c1c48227061a24fc03c405383960364152807b009e034c02c88b700124fb400893a70346144407380e100a60e241da83390622432c142815316022b44738869112cd014e02982a501c602fc1da82c321960392073c48b1e05039635e881d064a491a05fc21f017e42ec44e40e38346014c9f6880b065a177c21b848b11ba038c10f90bb021a2b42071c3b507da0f348b240d9801214f203cd0cb02a5013e069805900120364027940d0efa1234a0785dd098201ec03c80e30e42094c0b640e3834605b203cc009281e4fb428881a3075e0e8471281f90bee0cbc03c838704860cdc1998fb881a7016445b8009024202b6027940f0bba1304a0680ad023e01ec03981f90e420a7c02780ed022102b628a95790bb2058a02cc0ad00b2002422c959b0086011c0698025023a56b40d9820103120f547b280bb036a1d741b2842d044e32a2069c0d308b2016402180e501c503363c180cc81cb0044078851881a711640218011049e0164069932501ca031c28c40e581a6038e22c8047120a1d7473a819081a756b400480d306ea14f4a7d802c81a71164ad68059004a566c100804703120f547b280bb036a1d7465440bb801208941c44059a60602b2009cfdd224e0c2488c40098012004c04980bb03d6016414080d30426110a069c01300b21cdc2ff40bb80b209d417d8666815f0b0c11386d4815b56b40f540ab956202bc58240598026016455881d315d6004c02c82812a0a0d0c223800901262c1c58280af06ea199c203405980260a041c68013011e016404985c703a24dc4055866717660c5481440ab86860e541ba95ad173202a4067828f1f81023e0e88b348013004c004811b011d002604787cd00120a7c26f84d109ba004c049828104ea199c0558217003e00040568105205240bc7e98e3b064a071c0e881dd061605cc2b583451fba06ec03986771c6e1bc45bf803f1ae902b63338083064a0502055c0130156075c05584df0cce0502055c0130cce024c814808f053e134426f80130f9a002421a8281071a137404983250656068c0558391037613147e98fc3204206a41478b988157134413a856b0a423bd204ec303224d023e009827503ee)) (q (ReplayFast.packedGroup 6 0xf542da94fb0711006600c912d02e643c200bc1ff006214f400184650042005c08e833900860144abf8090802f01ac04880110042005c94981b10006016c04b80fc802f008400181ff006214f415282b508ca005a010c031000607fc29e824f27ea119401e80d30e2a0b1ca10804a800707fc00180210012093c33382a501a64fd401981b1069200f416395c71cce1d72019c02103fe199c0008027083200cc22a81168067106428f87a8804f0a8c217800e8007000401480210cce32a406681130006045c22a80f4800707fc004829b049e008415293f50cce034c1da8349058e208435c800300e2571c033876f067d00761c4802700370f9c2d9400387160e1c1f4841306760f3c35c400183fe000401a92128003008c00e922523a603fc00182ef08fa492c9d98001006214f4019906f0906494421782a30572495400d91fb0cce135c47e86ef235e495c11480388037008c018853d0a2e006c0c4931521e900ce7658022803b14540074003a44a474c011806d01fe0bbc92593b30002000c8fd8091112a135c02190f5235e00cc837400380464894177924b2766000430591d301fe08f4001906f022a010c01890a3210214f41ff806311b246bc15286350dd618c41a488bb04c2494437789548007474c01180ff04ca50a442a882d0062000c29e81a90a2e007487a403384520994a178855105a4cc2011c033001e008c898817321ea011416f90f529c2024201ac00f054a0b7c1a4803c8067024c011c02d004619340408033206644c4184921302e2496401a821524ad00d61849213006a4fb400082470a7a13c49df837b235d00d616f84528067008c01685d920660c24909831d1319008e819802d2496008c300898e804700b407b817124b24f1416f93bf235e4b7490980352262021c0c0898f004647ec0a5885d27ba0c0497081f5000100b608183fb005a490492582dd206500b69e282a505be077c0ce87c480531f3401880e906d21f3404a802929f616d2014c3690f9a025410f401da62a006e1b48047008a0254069821f076e05d41fc930a801f00c40744005803606740f6801b000a02840194005803a006c00282a50cce089c18d4005803602840078005010e00a4077839d071900a6333801d801e006c002812680370014007801b003a07aa013c253017d007600d8009001e4fb406f80008037199c06c8465003a4fe431e801b004d007633380d9054a006c007800506fe1cfc00e808b0c3600a41c4835709ae1492014c5ed016d009e007873e8037199c00d800f033a038406c870b085d006e33e80050cce184c00480d927da412433282a50936115c30d8637009a3c8423c85250e2603cc2898160801f024c0078005033a0afc00d8009049e199c9fa804f08360124163401b833a003c15f8253000a0dd412780d929f6050c04881ef0092126c00d802c801f003c010c0d90261003e0ce82a503da009c32682a5001e00140ce80090126199c0778513285a11940fb8021123a1c2c28c8043135a420405a80a3052e000404f82671969009e0138029001e002412793f5009e001402c82f1058e0a6c2e5933480b3002412793f5009e0b1c14d93351e9e1bcc3d44029804e003c004824f27ea013c002818508ca03ec163829b0de603ec09d8bb2804f0a941b3400f812600a40138049001e02442b3802b00de08e4115402b8092093c05080912102226c00493d707464fd49f6843e8053009c0248093030a030c146940f012224fc3b54027800a003c049824f0142034c06c82a5004e253c03781ef0552158429293750321009e04980a10012001400780d30eba011c04894e1058d003e00782b10126005600480a0801f00540078027056e153431e83f10695009e0ce89ad09360aa42ad801b890e07da00ac19d0c1a25dc24d89ad27e201bc15b891d03ed003e0a681cf014d00169df80270052571c16680050052571c013801b002a0134090800f04c6038c01587b9068656b4042402b84c60aec9df8339089200ac4ae4015800a00a4ae3802700364efc02c8069068e005419c85c912ba01dc07d802b80560db42404077844e082200ad3bf066201dc95694210bb21d5c10680f9002a0fb43d140698052016400d820b29be176496c80c909350166ae394ab27460b52002c0292b8e0014013801b277e016405080d301b20a9428381a7059a01f41c494fb016101660148027277e314c166802918a6009c00d805901b20b6a02cc38900b2059c2ff40598052314c013801b05b60e2462993bf02e2049403483f301f2035c4ae4029804e006c9df8029011a05c4ad680590166024c1218389024a01a41f980828167141cad68171054a4efc115838907160494a7d83ab034e02c6025809d866201dc05e40598036009c014808d0a0e56b40b88009054a4efc1a1809d069208ac20482270816087416a807b009611445ed81a7010e03f410d80c7075a0e1c19788951fd20ca4009892100b23fca04ec027277e024c3d2408d8036009c042c0a103e1020e07c809c80d30fc40924029a77e24d4a39943101b202841c680291876041427b830705ba407a013c63b0cca184c21893bf0e7d006ea008083277e067400d80a100d2032c24681208037020c9df801b0916009c9f68009011a02cc0624027a77e020c034819d1fd2248406580b3010e3fca00dc083277e) (ReplayFast.packedGroup 6 0xd000206740044001800a003c00180050f9a004400a86bf06ba1d540058001000e166c19c8343003603540a7948b118e20548b6801f1745001e00f8b988003001400680010022001c007c01f17722eec3e7801c800f00143e6818500260b7c0034009800a1f3400c4007801e001c00b8008801b0034004400180020e3200ac0150f8d007e0e88008803b001c5d94019802a07da002c003000a0042007c00903a22d9a002c009000e111c0e8800f000a0614109801b08960072002c0090002001c00781d11732111c5dc8bb3067203541a181a300aa204c5a5808f05c6006400280eb116a0e3caa68f468033005400083cf07da0d0c19c81a30f0e0bf41c78f6a801f0024000801503a200641c68b99067203545b8801f001e2eec2a584730a0a2e3c2938366803f0024003800106860ce4039816f025a07445d983b1088e068c3c28213030a004c0cb839300360b2403f80750d7203c200cc009000e111c19c80d5034653ec00c8213030a004c16f801d802e2d9a00cc0151732003c2388473171e067403d856b097a001459a400f800e2ecc5cc8bbb13ae2dc2004c015001e0ed40008019001e0024055401980022c1c0008af700020064a81401b84ea0c3200cc015000e000400c88c51166003c0b283430672068c10987c706ba18fc4e483ef0f0a00245788b01160a081405280a9079e523c1f294eb0eb219e4aa383b906b20a2418982fe80330054000800f04261f1c004833901aa0d0c35f835d15e2522c2cd838d0a2e0f2a009c21308d1002600086090002004c57581850002007455d8447160a2c1c00d94fb15fa00640048afb080650e4572401d835a000a00cc01506cd004e0098019000206741868b068037001c000801b1601004e00380011602000c00c84470026006e3e78b0480270004573800106720d0c0d187ab002650c43ba81590036026a009c0150002001c03d83e101aa067458080130c0611c42b5851107bd006e003866680330004575401783b207445d18001002e074400c800b2a0a2ecca7d868707910066000801708060e34a7d85c6802f005c0958579027a0f14057830e802f00042bc813d078a0fb40e88b71061e1d242e88074802b0004044401380022bda006c0012a0a111c9b84007800200340038136801b4dc4003c001001a1f34001839506ea0c4422383ed019e09d40ff842d000e1af401f80a903c241b482b400d800600441ca83750622111c11383ed04ea10b400680010d7a033c113803f01520784836905880234dc4007c001026d0036000825d06c2024c01680230a2e0362003c227012a0b141ae80d90eda13ea001d5050003000c0078667000e00bc00040038142003c33380070002089c38580d9001a53ec0a180bb043e024402380430005001e00880a10012003c00d8667056a23f406c800d0242047c1bf8427000e1c2431b8705069203dc33280e10f1a10142ed8db3051a004c28f86ec8027026402f805101a1001e08f81210142003c00d8667056a003400880d900260d2438980f7021218340148699018209fc05b827b003a4b3c0034013801e199c00882270b6a02840078667044e036400694fb0176087c05b401187c6003e006800f0022047c0f5942105760052008c0110141003e050800f002300840e5807b009e0364004800d0036004c030804b00e2141c08a82210122225496c856b002217942ec85e30076126c0028019120a005ca7d821f2229004e0508021039601ec02780d90012003400d817d02e6004c02580710a0e04541108091112a4b642b580110bca17642f1803b0936001486c801700330ed41a1801f0e9e006200fc227076a0d0c16786b4802f028405d8904802705cc050824f001200349fa8200801f0284027800d0026003c0bd90290142013c00a834300360ed4006801302e603740bd81eb023e5084004834502aa402c4a58fd30dea36341918381035e057200ac00d0142013c00980dd01b207ac090811f013201f41c494fb0139003e00681eb023e508409080a101b2051c38880e3039619f400f8ed3006e123c0598078801b0284006800907b5003600d80a103360d2400a80ed11be0174002841b001a084c482400d801a028400a84d10a7a006c2b0807b0336159408786a5082201bcab7805d01da237c20d8005001e005c38886f300ca04ec5994017802a066c05084d1003655bc006934b0c3e176c2ec80ed000a4ee41a4893f0dda0ad4113802b065a039200ac0a100f6006c1a4819b002e069c00a853d02c6009c012802f844e16d2012c01b00f6005c0cd81a70142005429e8163004a009e00d94fb01e64f6c2c74025801e01ec00d801703360034381801502c616d42ee80050bb61764050853d00360d243e6819d01720c341da86e30de6116429287550cd250e4128400d8242006c03d8017001e066c050800d0a421c84056956f00a5003608f8e250082003200dc0a1054a04bc07440178142015c22f8162801f00540d54001804e0002001c49b01cd00060108003001e1c4c31b8031002e000433285db005e009400d400f80060084007842f0aa20004152834905be183400b8029049e23f43329049028a4fd431d852508b24ecc1c2833f07161ef40a440318006025c00b85b48043000c38a829103fe00c429e80030e2e0a6c00b80010052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30242 : (runProg 6 (evenMask 217) (s30242,get4 s30242 0) p30242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h76 h78 h80 h84 h88 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30242 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3315 u124 124),Z6811,(R u1 Z3 1)⟩,⟨Z927,Z4354,Z7718,Z927⟩,⟨Z1624,Z5256,Z1624,Z1624⟩,⟨(R u49 Z2527 49),Z5862,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z141,Z3550,(R (R Z7087 u40 40) u104 104),Z141⟩,⟨(R Z1142 u88 88),(R (R Z4699 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1941,(R Z5383 u84 84),Z1941,Z1941⟩,⟨Z2742,Z6128,Z2742,Z2742⟩⟩,⟨⟨Z354,Z3799,Z7286,Z354⟩,⟨Z1307,(R (R Z4898 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2211,Z5502,Z2211,Z2211⟩,⟨Z2862,Z6384,Z2862,Z2862⟩⟩,⟨⟨(R u12 Z573 12),(R Z4144 u78 78),Z7555,(R u12 Z573 12)⟩,⟨Z1440,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2339 45),(R (R (R Z5669 u60 60) u100 100) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6576,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,(R (R Z6848 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R Z984 u84 84),(R (R Z4504 u60 60) u124 124),(R (R Z7773 u40 40) u104 104),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5295 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z5966,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R (R Z7150 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1172,(R Z4751 u78 78),Z1172,Z1172⟩,⟨(R Z1976 u104 104),(R Z5408 u84 84),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2772,Z6192,Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3847,Z7368,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1348,(R (R Z5074 u78 78) u84 84),Z1348,Z1348⟩,⟨Z2237,(R (R Z5539 u60 60) u124 124),Z2237,Z2237⟩,⟨(R u113 Z2928 113),Z6426,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4178 u60 60) u78 78) u124 124),(R (R Z7597 u40 40) u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1487 93),(R Z5173 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2396 45),Z5738,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3205,(R (R Z6618 u40 40) u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,Z6877,(R u1 Z45 1)⟩,⟨Z1002,(R Z4567 u100 100),(R (R Z7802 u40 40) u104 104),Z1002⟩,⟨Z1763,(R (R Z5319 u84 84) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2613 113),Z6006,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,Z3677,Z7208,Z285⟩,⟨Z1203,(R Z4788 u84 84),Z1203,Z1203⟩,⟨Z2133,(R (R Z5428 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2791,Z6244,Z2791,Z2791⟩⟩,⟨⟨Z495,Z3881,(R (R Z7493 u40 40) u104 104),Z495⟩,⟨Z1380,(R Z5091 u78 78),Z1380,Z1380⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z5571,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z2989,(R Z6472 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z779 16),(R Z4223 u103 103),(R Z7637 u88 88),(R u16 Z779 16)⟩,⟨(R u29 Z1505 29),(R Z5194 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2484 u80 80),(R (R (R Z5780 u60 60) u100 100) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3255,Z6722,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,(R (R Z6993 u40 40) u104 104),(R u1 Z100 1)⟩,⟨Z1095,(R (R (R Z4638 u60 60) u103 103) u124 124),Z7847,Z1095⟩,⟨Z1822,(R Z5345 u84 84),Z1822,Z1822⟩,⟨(R (R Z2676 u84 84) u124 124),Z6066,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z323,Z3737,Z7245,Z323⟩,⟨Z1219,Z4825,Z1219,Z1219⟩,⟨Z2178,(R Z5469 u100 100),Z2178,Z2178⟩,⟨Z2831,Z6352,Z2831,Z2831⟩⟩,⟨⟨Z551,Z4034,(R (R Z7514 u40 40) u104 104),Z551⟩,⟨Z1409,(R Z5114 u78 78),Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3023 u60 60),Z6524,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z4276 u84 84) u100 100),(R Z7677 u88 88),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u29 Z1566 29),Z5218,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),(R Z5827 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3284,Z6773,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3319,(R Z6818 u88 88),(R u1 Z11 1)⟩,⟨(R Z931 u84 84),Z4364,(R (R Z7742 u40 40) u104 104),(R Z931 u84 84)⟩,⟨Z1639,(R (R Z5265 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u49 Z2531 49),(R (R Z5866 u60 60) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z164,Z3574,Z7100,Z164⟩,⟨Z1146,(R (R Z4710 u60 60) u124 124),Z1146,Z1146⟩,⟨(R Z1948 u40 40),(R Z5389 u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2749,(R (R Z6140 u40 40) u104 104),Z2749,Z2749⟩⟩,⟨⟨Z359,Z3813,Z7313,Z359⟩,⟨Z1323,(R (R Z5057 u78 78) u84 84),Z1323,Z1323⟩,⟨Z2218,Z5516,Z2218,Z2218⟩,⟨Z2871,Z6394,Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R Z4152 u78 78) u100 100),(R Z7571 u88 88),(R u16 (R u12 Z577 12) 16)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5157 u78 78) u103 103),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2360 109),Z5700,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6586,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,(R (R Z6857 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z990,(R Z4523 u103 103),Z7778,Z990⟩,⟨Z1723,Z5305,Z1723,Z1723⟩,⟨(R u49 Z2579 49),Z5978,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z261,Z3632,Z7157,Z261⟩,⟨Z1187,(R Z4757 u78 78),Z1187,Z1187⟩,⟨(R Z2000 u40 40),(R (R (R Z5412 u60 60) u84 84) u124 124),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2776,Z6200,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z440 65),Z3857,(R (R Z7372 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1355,(R (R (R Z5078 u78 78) u84 84) u100 100),Z1355,Z1355⟩,⟨Z2244,Z5554,Z2244,Z2244⟩,⟨Z2946,Z6434,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z682 16),(R Z4184 u78 78),(R (R Z7607 u40 40) u104 104),(R u16 Z682 16)⟩,⟨(R u93 Z1491 93),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z5745,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3209,(R (R Z6628 u40 40) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R (R Z6951 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z1006,(R Z4584 u100 100),(R (R Z7806 u40 40) u104 104),Z1006⟩,⟨Z1783,(R Z5323 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2617 113),Z6016,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3684,(R Z7215 u88 88),(R Z294 u78 78)⟩,⟨Z1207,Z4799,Z1207,Z1207⟩,⟨Z2156,Z5438,Z2156,Z2156⟩,⟨Z2801,Z6256,Z2801,Z2801⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3885,Z7498,(R (R Z508 u76 76) u78 78)⟩,⟨Z1384,(R Z5098 u78 78),Z1384,Z1384⟩,⟨(R u45 Z2301 45),Z5577,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2993 u124 124),(R Z6484 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4236,(R (R (R Z7660 u40 40) u88 88) u104 104),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u29 Z1509 29),(R Z5199 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),(R Z5791 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3261,(R Z6736 u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R (R Z7010 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1109,(R Z4648 u103 103),Z1109,Z1109⟩,⟨Z1832,(R Z5352 u84 84),Z1832,Z1832⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z6082,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z331,Z3758,Z7263,Z331⟩,⟨Z1225,Z4854,Z1225,Z1225⟩,⟨Z2185,Z5476,Z2185,Z2185⟩,⟨(R Z2837 u103 103),Z6360,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z559 u76 76),Z4042,(R (R Z7523 u40 40) u104 104),(R Z559 u76 76)⟩,⟨Z1413,(R Z5127 u78 78),Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R Z5630 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3042,Z6536,Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4297 u84 84),(R (R Z7689 u40 40) u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5227 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R Z5831 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3294,(R Z6794 u88 88),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,(R Z6828 u88 88),(R u65 Z20 65)⟩,⟨Z936,Z4406,(R (R Z7746 u40 40) u104 104),Z936⟩,⟨(R Z1655 u80 80),Z5281,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),(R (R Z5870 u60 60) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3579,(R Z7112 u88 88),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1153,Z4716,Z1153,Z1153⟩,⟨Z1967,(R (R Z5396 u84 84) u103 103),Z1967,Z1967⟩,⟨Z2757,Z6164,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z367 16),Z3821,Z7325,(R u16 Z367 16)⟩,⟨Z1333,(R Z5062 u78 78),Z1333,Z1333⟩,⟨Z2222,Z5526,Z2222,Z2222⟩,⟨(R (R Z2889 u88 88) u104 104),Z6406,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4160 u78 78) u103 103),(R Z7575 u88 88),(R u12 Z581 12)⟩,⟨(R u29 Z1473 29),(R Z5163 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R (R (R Z5714 u60 60) u100 100) u124 124),Z2382,Z2382⟩,⟨Z3176,(R (R Z6602 u40 40) u104 104),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3384,(R (R Z6861 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z994,Z4536,Z7786,Z994⟩,⟨Z1737,(R (R Z5310 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2589 49),Z5988,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z267,Z3641,Z7177,Z267⟩,⟨Z1194,(R (R (R Z4765 u60 60) u78 78) u124 124),Z1194,Z1194⟩,⟨(R u45 Z2084 45),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2780,Z6216,Z2780,Z2780⟩⟩,⟨⟨Z455,Z3873,(R (R Z7376 u40 40) u104 104),Z455⟩,⟨Z1359,(R (R Z5083 u78 78) u84 84),Z1359,Z1359⟩,⟨(R u12 Z2251 12),(R Z5559 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2965,(R Z6452 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z750,(R Z4192 u84 84),Z7612,Z750⟩,⟨(R u93 Z1495 93),(R Z5186 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),Z5749,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3229,Z6648,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R Z6973 u88 88),(R u65 Z69 65)⟩,⟨Z1042,Z4596,(R (R Z7811 u40 40) u104 104),Z1042⟩,⟨Z1811,(R Z5328 u84 84),Z1811,Z1811⟩,⟨Z2647,Z6046,Z2647,Z2647⟩⟩,⟨⟨(R Z298 u78 78),Z3708,(R Z7227 u88 88),(R Z298 u78 78)⟩,⟨Z1211,(R (R Z4810 u60 60) u124 124),Z1211,Z1211⟩,⟨Z2164,Z5449,Z2164,Z2164⟩,⟨Z2810,Z6266,Z2810,Z2810⟩⟩,⟨⟨(R u12 Z513 12),(R Z3980 u78 78),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u12 Z513 12)⟩,⟨Z1390,(R Z5104 u78 78),Z1390,Z1390⟩,⟨(R u109 Z2314 109),(R (R Z5581 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,Z6500,Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R (R Z4244 u60 60) u124 124),(R (R (R Z7665 u40 40) u88 88) u104 104),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u93 Z1530 93),(R Z5204 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2495 49),Z5810,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3267,Z6753,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3538,Z7017,(R u65 Z118 65)⟩,⟨Z1117,Z4667,Z1117,Z1117⟩,⟨Z1871,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6106,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,Z3765,(R (R Z7269 u40 40) u104 104),Z343⟩,⟨(R u29 Z1255 29),(R (R Z4873 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,(R Z5484 u103 103),Z2189,Z2189⟩,⟨Z2841,(R (R Z6369 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z563 u76 76),(R Z4124 u78 78),(R (R Z7541 u40 40) u104 104),(R Z563 u76 76)⟩,⟨Z1418,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1418,Z1418⟩,⟨(R u45 Z2331 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3046 u124 124),Z6544,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4306 u84 84),(R (R Z7706 u40 40) u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5233,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3304,Z6799,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R (R Z6840 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z962,Z4420,(R (R Z7769 u40 40) u104 104),Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5286 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z5954,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3593,(R (R Z7145 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1167,(R (R Z4726 u60 60) u124 124),Z1167,Z1167⟩,⟨(R Z1972 u104 104),(R Z5401 u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2764,Z6182,Z2764,Z2764⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3827,(R (R Z7354 u40 40) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1342,(R Z5069 u78 78),Z1342,Z1342⟩,⟨Z2231,(R Z5534 u103 103),Z2231,Z2231⟩,⟨Z2893,Z6414,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z585 12),(R Z4170 u78 78),Z7581,(R u12 Z585 12)⟩,⟨(R u29 Z1483 29),(R (R (R (R Z5169 u60 60) u78 78) u103 103) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),(R Z5728 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3183,(R (R Z6610 u40 40) u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,Z6870,(R u1 Z41 1)⟩,⟨Z998,(R (R Z4544 u60 60) u124 124),(R (R Z7797 u40 40) u104 104),Z998⟩,⟨(R Z1759 u100 100),(R Z5315 u84 84),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2603 113),Z5996,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z273,Z3649,(R Z7203 u88 88),Z273⟩,⟨(R Z1198 u88 88),Z4779,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5423 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2784,Z6228,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z471 12),Z3877,Z7391,(R u12 Z471 12)⟩,⟨Z1370,(R (R Z5087 u78 78) u84 84),Z1370,Z1370⟩,⟨Z2269,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2269,Z2269⟩,⟨(R Z2972 u60 60),(R (R (R Z6462 u40 40) u88 88) u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4210,Z7622,(R Z773 u80 80)⟩,⟨(R u93 Z1499 93),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2467,(R (R (R Z5758 u60 60) u100 100) u124 124),Z2467,Z2467⟩,⟨Z3237,Z6662,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R Z6981 u88 88),Z88⟩,⟨(R u93 Z1077 93),Z4616,(R (R Z7817 u40 40) u104 104),(R u93 Z1077 93)⟩,⟨(R Z1815 u100 100),(R Z5334 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2652 u60 60),(R Z6056 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z309,Z3721,(R (R Z7240 u40 40) u104 104),Z309⟩,⟨Z1215,(R Z4818 u103 103),Z1215,Z1215⟩,⟨Z2174,Z5460,Z2174,Z2174⟩,⟨Z2818,Z6280,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z522 12),Z3994,(R Z7508 u88 88),(R u12 Z522 12)⟩,⟨Z1396,(R Z5110 u78 78),Z1396,Z1396⟩,⟨(R u109 Z2318 109),(R (R Z5595 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3015,Z6512,Z3015,Z3015⟩⟩,⟨⟨(R u16 Z792 16),(R Z4254 u84 84),(R Z7669 u88 88),(R u16 Z792 16)⟩,⟨(R u29 Z1554 29),Z5210,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3274,Z6768,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3543,Z7030,(R u65 Z128 65)⟩,⟨Z1131,(R (R Z4684 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u109 Z1906 109),(R (R (R Z5374 u84 84) u100 100) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6120,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3774,Z7275,(R Z350 u103 103)⟩,⟨(R u93 Z1287 93),(R Z4882 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2203,Z5495,Z2203,Z2203⟩,⟨Z2853,Z6376,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z569 12),(R Z4132 u78 78),(R (R Z7545 u40 40) u104 104),(R u12 Z569 12)⟩,⟨(R u12 Z1425 12),(R Z5141 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2335 45),(R (R Z5651 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3050 u124 124),(R (R Z6569 u40 40) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z906,Z4334,(R (R Z7710 u40 40) u104 104),Z906⟩,⟨(R u93 Z1594 93),Z5245,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3311 u124 124),Z6805,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3316 u124 124),Z6812,(R u1 Z4 1)⟩,⟨Z928,Z4356,(R (R Z7733 u40 40) u104 104),Z928⟩,⟨(R u16 Z1625 16),Z5259,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2528 49),(R (R Z5863 u60 60) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3551,Z7089,(R u12 Z159 12)⟩,⟨(R Z1143 u88 88),(R (R Z4700 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,(R Z5385 u84 84),Z1943,Z1943⟩,⟨Z2743,Z6130,Z2743,Z2743⟩⟩,⟨⟨(R u16 Z355 16),Z3800,Z7289,(R u16 Z355 16)⟩,⟨Z1316,Z4899,Z1316,Z1316⟩,⟨Z2212,(R (R Z5503 u60 60) u124 124),Z2212,Z2212⟩,⟨(R Z2864 u40 40),Z6386,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4146 u78 78),Z7556,(R u12 Z574 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5146 u78 78),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2356 109),Z5675,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6578,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3353,Z6849,(R u65 Z29 65)⟩,⟨(R Z985 u84 84),(R Z4516 u100 100),(R (R Z7774 u40 40) u104 104),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5299,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z5968,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3614,(R (R Z7151 u40 40) u104 104),Z244⟩,⟨Z1173,(R (R Z4752 u78 78) u84 84),Z1173,Z1173⟩,⟨Z1996,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1996,Z1996⟩,⟨Z2773,Z6194,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z408 1),Z3848,Z7369,(R u1 Z408 1)⟩,⟨Z1349,(R (R Z5075 u78 78) u84 84),Z1349,Z1349⟩,⟨Z2238,Z5541,Z2238,Z2238⟩,⟨(R u113 Z2933 113),Z6428,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4179 u60 60) u78 78) u124 124),Z7599,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2397 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3206,(R (R Z6620 u40 40) u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,(R (R Z6893 u40 40) u104 104),(R u65 Z62 65)⟩,⟨Z1003,(R Z4576 u100 100),(R (R Z7803 u40 40) u104 104),Z1003⟩,⟨Z1765,(R Z5320 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z6008,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z286,Z3680,Z7209,Z286⟩,⟨Z1204,(R (R Z4789 u84 84) u100 100),Z1204,Z1204⟩,⟨Z2136,Z5432,Z2136,Z2136⟩,⟨Z2795,(R Z6246 u88 88),Z2795,Z2795⟩⟩,⟨⟨Z505,Z3882,Z7494,Z505⟩,⟨Z1381,(R Z5093 u78 78),Z1381,Z1381⟩,⟨(R u45 Z2297 45),Z5573,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,(R Z6476 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z780 16),(R Z4224 u103 103),(R Z7638 u88 88),(R u16 Z780 16)⟩,⟨(R u29 Z1506 29),(R Z5196 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z5783 u60 60) u100 100) u124 124),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3258,(R (R Z6723 u40 40) u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,Z7000,(R u1 Z101 1)⟩,⟨Z1098,(R (R (R Z4639 u60 60) u103 103) u124 124),Z7851,Z1098⟩,⟨Z1826,(R Z5347 u84 84),Z1826,Z1826⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z6070 u40 40) u104 104),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z325,Z3738,(R (R Z7249 u40 40) u104 104),Z325⟩,⟨Z1220,Z4831,Z1220,Z1220⟩,⟨Z2182,(R (R (R Z5470 u60 60) u100 100) u124 124),Z2182,Z2182⟩,⟨(R Z2834 u103 103),(R Z6354 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z555,Z4036,Z7515,Z555⟩,⟨Z1410,(R Z5116 u78 78),Z1410,Z1410⟩,⟨(R u109 Z2323 109),(R (R Z5622 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3025,Z6528,Z3025,Z3025⟩⟩,⟨⟨(R u16 Z801 16),(R Z4277 u84 84),(R Z7681 u88 88),(R u16 Z801 16)⟩,⟨(R u29 Z1567 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R Z5828 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3286 u60 60),Z6775,(R Z3286 u60 60),(R Z3286 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,(R (R (R Z6821 u40 40) u88 88) u104 104),(R u1 Z12 1)⟩,⟨(R Z932 u84 84),Z4378,(R (R Z7743 u40 40) u104 104),(R Z932 u84 84)⟩,⟨Z1645,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2532 49),(R (R Z5867 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3575,Z7101,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1147 u88 88),(R (R Z4711 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,(R (R Z5392 u84 84) u103 103),Z1956,Z1956⟩,⟨Z2750,Z6150,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z361 16),Z3816,Z7314,(R u16 Z361 16)⟩,⟨Z1327,(R Z5058 u78 78),Z1327,Z1327⟩,⟨Z2219,(R (R Z5518 u60 60) u124 124),Z2219,Z2219⟩,⟨Z2877,Z6396,Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R Z4155 u78 78),(R Z7572 u88 88),(R u16 (R u12 Z578 12) 16)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5160 u78 78),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2361 109),Z5701,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,Z6588,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,(R (R Z6858 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z991,(R Z4524 u103 103),Z7781,Z991⟩,⟨Z1733,(R (R Z5307 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u49 Z2586 49),Z5980,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z262,Z3633,Z7162,Z262⟩,⟨Z1190,(R (R Z4758 u78 78) u100 100),Z1190,Z1190⟩,⟨(R Z2001 u40 40),(R Z5413 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2777,(R (R Z6202 u40 40) u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R (R Z7373 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z5079 u78 78) u84 84),Z1356,Z1356⟩,⟨(R u12 Z2246 12),(R (R Z5556 u60 60) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2952,Z6436,Z2952,Z2952⟩⟩,⟨⟨Z696,(R Z4187 u78 78),(R (R Z7608 u40 40) u104 104),Z696⟩,⟨(R u93 Z1492 93),(R Z5181 u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),Z5746,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3211,Z6630,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,Z6952,(R u65 Z66 65)⟩,⟨Z1007,(R Z4588 u100 100),(R (R Z7807 u40 40) u104 104),Z1007⟩,⟨Z1788,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1788,Z1788⟩,⟨Z2626,Z6020,Z2626,Z2626⟩⟩,⟨⟨(R Z295 u78 78),Z3686,Z7216,(R Z295 u78 78)⟩,⟨Z1208,Z4802,Z1208,Z1208⟩,⟨Z2157,(R (R Z5440 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2803,Z6258,Z2803,Z2803⟩⟩,⟨⟨(R Z509 u76 76),Z3886,Z7499,(R Z509 u76 76)⟩,⟨Z1385,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1385,Z1385⟩,⟨(R u45 Z2306 45),(R (R Z5578 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2994 u124 124),Z6494,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4240,(R (R (R Z7661 u40 40) u88 88) u104 104),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u29 Z1510 29),(R (R Z5200 u84 84) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2492 49),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3263,(R (R Z6740 u40 40) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,(R (R Z7011 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z1111,Z4656,Z1111,Z1111⟩,⟨Z1833,(R (R Z5353 u84 84) u100 100),Z1833,Z1833⟩,⟨Z2681,Z6084,Z2681,Z2681⟩⟩,⟨⟨Z332,Z3759,Z7264,Z332⟩,⟨Z1226,(R (R Z4856 u60 60) u124 124),Z1226,Z1226⟩,⟨Z2186,(R (R Z5478 u60 60) u124 124),Z2186,Z2186⟩,⟨(R Z2838 u103 103),Z6362,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z560 u76 76),Z4044,(R (R Z7531 u40 40) u104 104),(R Z560 u76 76)⟩,⟨Z1414,(R Z5131 u78 78),Z1414,Z1414⟩,⟨(R u109 Z2328 109),Z5633,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3043,(R (R Z6538 u40 40) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4298 u84 84),Z7696,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),Z5229,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3298,Z6795,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R (R Z6831 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z941,(R (R Z4410 u60 60) u124 124),(R (R Z7747 u40 40) u104 104),Z941⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5282 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z5871,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3586,(R Z7117 u88 88),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1154,(R (R Z4722 u60 60) u124 124),Z1154,Z1154⟩,⟨Z1968,(R Z5398 u84 84),Z1968,Z1968⟩,⟨Z2760,Z6170,Z2760,Z2760⟩⟩,⟨⟨(R u16 Z370 16),Z3823,Z7326,(R u16 Z370 16)⟩,⟨Z1335,(R Z5064 u78 78),Z1335,Z1335⟩,⟨Z2223,Z5527,Z2223,Z2223⟩,⟨(R (R Z2890 u88 88) u104 104),Z6408,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R Z4164 u78 78),(R Z7576 u88 88),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1474 29),(R Z5164 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),Z5720,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3180,(R (R Z6604 u40 40) u104 104),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3385,(R (R Z6862 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z995,Z4538,Z7790,Z995⟩,⟨Z1755,(R (R Z5311 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2590 49),Z5990,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z269,Z3642,Z7179,Z269⟩,⟨(R Z1195 u88 88),(R Z4768 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2095 45),(R Z5417 u84 84),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2781,Z6218,Z2781,Z2781⟩⟩,⟨⟨Z459,Z3874,Z7377,Z459⟩,⟨Z1360,(R (R Z5084 u78 78) u84 84),Z1360,Z1360⟩,⟨(R u12 Z2255 12),(R Z5560 u103 103),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2968 u60 60),(R Z6456 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z767,Z4194,Z7614,Z767⟩,⟨(R u93 Z1496 93),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,(R (R Z5750 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3232,Z6656,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R (R (R Z6974 u40 40) u88 88) u104 104),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4604,(R (R Z7813 u40 40) u104 104),(R u29 Z1044 29)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5329 u84 84),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2649 u60 60),Z6048,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z299 u78 78),Z3710,(R Z7229 u88 88),(R Z299 u78 78)⟩,⟨Z1212,Z4811,Z1212,Z1212⟩,⟨Z2165,(R (R Z5451 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2812,Z6270,Z2812,Z2812⟩⟩,⟨⟨(R u12 Z516 12),Z3984,(R Z7505 u88 88),(R u12 Z516 12)⟩,⟨Z1391,(R Z5106 u78 78),Z1391,Z1391⟩,⟨(R u109 Z2315 109),(R (R Z5584 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2998 u124 124),(R (R Z6502 u40 40) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4251,(R (R (R Z7666 u40 40) u88 88) u104 104),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1531 93),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2496 49),(R (R Z5811 u60 60) u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3268,(R (R Z6756 u40 40) u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3539,Z7021,(R u65 Z125 65)⟩,⟨Z1119,Z4668,Z1119,Z1119⟩,⟨(R u45 Z1873 45),(R Z5361 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),Z6108,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z347,Z3767,(R (R Z7270 u40 40) u104 104),Z347⟩,⟨(R u29 Z1260 29),Z4874,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2197,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2197,Z2197⟩,⟨Z2844,(R (R Z6370 u40 40) u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z4126 u78 78) u84 84),(R (R Z7542 u40 40) u104 104),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u12 Z1419 12),(R Z5136 u78 78),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2332 45),Z5646,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3047 u124 124),Z6546,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4314,(R (R Z7707 u40 40) u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5234,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R (R Z5844 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3305,Z6800,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,Z6843,(R u65 Z25 65)⟩,⟨Z979,(R (R Z4458 u60 60) u124 124),(R (R Z7770 u40 40) u104 104),Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5288 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z5958,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3594,(R (R Z7146 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1169,(R (R Z4727 u60 60) u124 124),Z1169,Z1169⟩,⟨(R Z1973 u104 104),(R Z5403 u84 84),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2768,(R Z6186 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3829,Z7357,(R (R Z402 u88 88) u104 104)⟩,⟨Z1344,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1344,Z1344⟩,⟨Z2233,Z5536,Z2233,Z2233⟩,⟨(R u49 Z2895 49),Z6416,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4172 u78 78),Z7582,(R u12 Z589 12)⟩,⟨(R u93 Z1484 93),(R (R Z5170 u78 78) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3195,(R (R Z6612 u40 40) u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,Z6871,(R u1 Z42 1)⟩,⟨Z999,Z4550,(R (R Z7798 u40 40) u104 104),Z999⟩,⟨(R Z1760 u100 100),(R Z5316 u84 84),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2604 113),(R (R Z5998 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z276,Z3651,Z7204,Z276⟩,⟨(R Z1199 u88 88),(R (R Z4781 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),Z5425,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2785,Z6238,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z472 12),Z3878,Z7397,(R u12 Z472 12)⟩,⟨Z1374,(R Z5088 u78 78),Z1374,Z1374⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5564 u103 103),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2978,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R Z774 u80 80),Z4212,Z7628,(R Z774 u80 80)⟩,⟨Z1500,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1500,Z1500⟩,⟨Z2473,(R (R (R Z5771 u60 60) u100 100) u124 124),Z2473,Z2473⟩,⟨Z3242,Z6676,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,(R (R Z6984 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z4619,Z7821,(R u93 Z1082 93)⟩,⟨(R Z1817 u103 103),(R Z5335 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2653 u60 60),Z6058,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z310,Z3722,Z7241,Z310⟩,⟨Z1216,Z4820,Z1216,Z1216⟩,⟨Z2175,(R (R Z5461 u60 60) u124 124),Z2175,Z2175⟩,⟨Z2820,Z6282,Z2820,Z2820⟩⟩,⟨⟨Z531,Z4006,(R Z7509 u88 88),Z531⟩,⟨Z1406,(R Z5111 u78 78),Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z5601,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,Z6518,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z793 16),(R Z4256 u84 84),(R Z7673 u88 88),(R u16 Z793 16)⟩,⟨(R u29 Z1555 29),Z5211,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z5823 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3278,Z6769,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3545,Z7033,(R u65 Z129 65)⟩,⟨Z1139,Z4687,Z1139,Z1139⟩,⟨(R Z1920 u103 103),(R (R Z5376 u84 84) u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,(R Z6122 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z351 u103 103),Z3793,Z7279,(R Z351 u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z4886 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2207,(R (R Z5496 u60 60) u124 124),Z2207,Z2207⟩,⟨Z2855,Z6378,Z2855,Z2855⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z4134 u78 78),Z7546,(R u16 (R u12 Z570 12) 16)⟩,⟨(R u12 Z1427 12),(R Z5142 u78 78),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2336 45),Z5652,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3051,(R (R Z6570 u40 40) u104 104),Z3051,Z3051⟩⟩,⟨⟨Z907,Z4336,(R (R Z7711 u40 40) u104 104),Z907⟩,⟨(R u93 Z1595 93),Z5246,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z5859,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3312 u124 124),(R Z6806 u88 88),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,Z6815,(R u1 Z6 1)⟩,⟨Z929,(R (R Z4358 u60 60) u124 124),Z7739,Z929⟩,⟨(R u16 Z1626 16),(R Z5260 u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2529 49),Z5864,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z160,Z3566,(R Z7095 u88 88),Z160⟩,⟨(R Z1144 u88 88),Z4704,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1945 u40 40),(R (R (R Z5387 u60 60) u84 84) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2746,Z6136,Z2746,Z2746⟩⟩,⟨⟨Z356,Z3810,Z7309,Z356⟩,⟨Z1321,(R (R Z4901 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2213,(R (R Z5506 u60 60) u124 124),Z2213,Z2213⟩,⟨Z2867,Z6388,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z575 12),(R Z4147 u78 78),(R Z7567 u88 88),(R u12 Z575 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5147 u78 78),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2357 109),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6582,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,Z6855,(R u65 Z30 65)⟩,⟨(R Z986 u84 84),Z4519,(R (R Z7775 u40 40) u104 104),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5300 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),Z5974,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3615,Z7152,Z247⟩,⟨Z1174,(R Z4753 u78 78),Z1174,Z1174⟩,⟨(R Z1998 u40 40),(R Z5410 u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2774,Z6196,Z2774,Z2774⟩⟩,⟨⟨Z429,Z3850,(R (R Z7370 u40 40) u104 104),Z429⟩,⟨Z1353,(R (R Z5076 u78 78) u84 84),Z1353,Z1353⟩,⟨Z2241,(R Z5544 u100 100),Z2241,Z2241⟩,⟨(R u113 Z2934 113),Z6430,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4180 u60 60) u78 78) u124 124),(R (R Z7605 u40 40) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5177 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z5743,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3207,(R (R Z6622 u40 40) u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,Z6916,(R u65 Z63 65)⟩,⟨Z1004,(R (R (R Z4579 u60 60) u100 100) u124 124),(R (R Z7804 u40 40) u104 104),Z1004⟩,⟨Z1770,(R Z5321 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2615 113),Z6012,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z289,Z3682,Z7210,Z289⟩,⟨Z1205,(R (R (R Z4796 u60 60) u84 84) u124 124),Z1205,Z1205⟩,⟨Z2150,Z5434,Z2150,Z2150⟩,⟨Z2796,Z6252,Z2796,Z2796⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3883,Z7495,(R (R Z506 u76 76) u78 78)⟩,⟨Z1382,(R Z5096 u78 78),Z1382,Z1382⟩,⟨(R u45 Z2298 45),(R (R Z5574 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2991,(R Z6478 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z781 16),Z4228,(R (R (R Z7644 u40 40) u88 88) u104 104),(R u16 Z781 16)⟩,⟨(R u29 Z1507 29),(R Z5197 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z5786 u60 60) u100 100) u124 124),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3259,Z6734,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R (R Z7001 u40 40) u104 104),(R u1 Z102 1)⟩,⟨Z1107,(R Z4643 u103 103),Z1107,Z1107⟩,⟨Z1827,(R Z5348 u84 84),Z1827,Z1827⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z6072 u40 40) u104 104),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z328,Z3739,Z7255,Z328⟩,⟨Z1222,(R (R Z4835 u60 60) u124 124),Z1222,Z1222⟩,⟨Z2183,(R Z5473 u103 103),Z2183,Z2183⟩,⟨Z2835,(R Z6356 u88 88),Z2835,Z2835⟩⟩,⟨⟨Z556,(R (R Z4038 u60 60) u124 124),Z7516,Z556⟩,⟨Z1411,(R Z5122 u78 78),Z1411,Z1411⟩,⟨(R u109 Z2324 109),(R Z5627 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3037,Z6530,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4294 u84 84),(R Z7683 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5224,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3292,Z6777,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R Z6823 u88 88),(R u1 Z18 1)⟩,⟨(R Z933 u84 84),(R Z4390 u103 103),(R (R Z7744 u40 40) u104 104),(R Z933 u84 84)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5277 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z5868,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3577,(R (R (R Z7110 u40 40) u88 88) u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨Z1148,(R (R Z4712 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1957,(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),Z1957,Z1957⟩,⟨Z2754,Z6154,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z364 16),Z3817,(R Z7320 u88 88),(R u16 Z364 16)⟩,⟨Z1328,(R Z5059 u78 78),Z1328,Z1328⟩,⟨Z2220,(R Z5524 u103 103),Z2220,Z2220⟩,⟨(R Z2887 u104 104),(R Z6402 u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4156 u78 78),(R Z7573 u88 88),(R u12 Z579 12)⟩,⟨(R u29 Z1468 29),(R Z5161 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),(R (R Z5702 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3169,Z6592,Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z35,Z3375,(R (R Z6859 u40 40) u104 104),Z35⟩,⟨Z992,Z4528,Z7782,Z992⟩,⟨Z1735,Z5308,Z1735,Z1735⟩,⟨(R u49 Z2587 49),(R Z5982 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z263,Z3637,Z7168,Z263⟩,⟨Z1191,(R Z4761 u78 78),Z1191,Z1191⟩,⟨(R Z2002 u40 40),(R Z5414 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2778,(R (R Z6204 u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R (R Z7374 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1357,(R (R Z5081 u78 78) u84 84),Z1357,Z1357⟩,⟨Z2247,Z5557,Z2247,Z2247⟩,⟨Z2953,Z6444,Z2953,Z2953⟩⟩,⟨⟨Z724,(R Z4188 u78 78),(R (R Z7610 u40 40) u104 104),Z724⟩,⟨(R u93 Z1493 93),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),(R (R Z5747 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3216,Z6636,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3465,(R Z6959 u88 88),(R u65 Z67 65)⟩,⟨Z1008,(R Z4591 u103 103),(R (R Z7808 u40 40) u104 104),Z1008⟩,⟨Z1789,(R Z5325 u84 84),Z1789,Z1789⟩,⟨Z2628,Z6024,Z2628,Z2628⟩⟩,⟨⟨Z296,Z3688,Z7220,Z296⟩,⟨Z1209,Z4804,Z1209,Z1209⟩,⟨Z2158,Z5442,Z2158,Z2158⟩,⟨Z2807,(R (R Z6262 u40 40) u104 104),Z2807,Z2807⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3892,Z7500,(R (R Z511 u76 76) u78 78)⟩,⟨Z1388,(R Z5100 u78 78),Z1388,Z1388⟩,⟨(R u45 Z2312 45),Z5579,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2995 u124 124),Z6496,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4242 u60 60) u124 124),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u16 Z785 16)⟩,⟨(R u93 Z1527 93),(R Z5202 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2493 49),(R (R Z5804 u60 60) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3264,Z6742,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3533,(R (R Z7013 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z1114,(R (R Z4663 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1834,(R Z5357 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z6086,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z334,Z3762,(R (R Z7266 u40 40) u104 104),Z334⟩,⟨Z1227,(R (R (R Z4865 u60 60) u100 100) u124 124),Z1227,Z1227⟩,⟨Z2187,Z5480,Z2187,Z2187⟩,⟨(R Z2839 u103 103),Z6364,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z561 u76 76),Z4046,(R (R Z7539 u40 40) u104 104),(R Z561 u76 76)⟩,⟨Z1415,(R Z5132 u78 78),Z1415,Z1415⟩,⟨Z2329,(R (R Z5635 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3044,(R (R Z6540 u40 40) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4302 u60 60) u84 84) u124 124),(R (R Z7697 u40 40) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5231,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3299,Z6797,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,Z6832,(R u65 Z22 65)⟩,⟨Z959,Z4414,Z7754,Z959⟩,⟨(R (R Z1657 u80 80) u88 88),Z5283,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R (R Z5872 u60 60) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3589,(R (R Z7120 u40 40) u104 104),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1155,(R (R Z4723 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1969,(R Z5399 u84 84),Z1969,Z1969⟩,⟨Z2762,Z6178,Z2762,Z2762⟩⟩,⟨⟨Z380,Z3825,(R (R Z7345 u40 40) u104 104),Z380⟩,⟨Z1336,(R (R Z5065 u78 78) u103 103),Z1336,Z1336⟩,⟨Z2224,(R (R Z5529 u60 60) u124 124),Z2224,Z2224⟩,⟨(R (R Z2891 u88 88) u104 104),Z6410,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R Z4167 u78 78),(R Z7577 u88 88),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u29 Z1475 29),(R (R Z5167 u78 78) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2384 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3181,(R (R Z6606 u40 40) u104 104),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3390,Z6863,(R u1 Z39 1)⟩,⟨Z996,(R (R Z4542 u60 60) u124 124),Z7793,Z996⟩,⟨Z1756,(R Z5313 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2591 49),Z5992,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z270,Z3644,(R (R Z7180 u40 40) u104 104),Z270⟩,⟨(R Z1196 u88 88),Z4769,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2096 45),Z5420,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2782,Z6222,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z460 12),Z3875,Z7379,(R u12 Z460 12)⟩,⟨Z1368,(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),Z1368,Z1368⟩,⟨(R u12 Z2257 12),(R Z5561 u103 103),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2969 u60 60),(R Z6458 u88 88),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4196,Z7619,(R Z771 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5188 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u16 Z2448 16),(R (R Z5751 u60 60) u124 124),(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3234,Z6658,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R Z6975 u88 88),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4608,(R (R Z7814 u40 40) u104 104),(R u93 Z1070 93)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5330 u84 84) u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2650 u60 60),Z6050,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z300,Z3718,(R (R (R Z7230 u40 40) u88 88) u104 104),Z300⟩,⟨Z1213,Z4815,Z1213,Z1213⟩,⟨Z2166,(R Z5456 u103 103),Z2166,Z2166⟩,⟨Z2815,Z6276,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z518 12),Z3991,(R Z7506 u88 88),(R u12 Z518 12)⟩,⟨Z1394,(R (R Z5107 u78 78) u103 103),Z1394,Z1394⟩,⟨(R u109 Z2316 109),(R (R Z5585 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R (R Z6504 u40 40) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4252,(R Z7667 u88 88),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1533 93),(R Z5206 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2499 49),(R (R Z5814 u60 60) u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3272,Z6757,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,Z7026,(R u65 Z126 65)⟩,⟨Z1127,(R (R Z4682 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u45 Z1885 45),(R Z5368 u84 84),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2714 113),Z6114,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3769,(R (R Z7271 u40 40) u104 104),(R Z348 u103 103)⟩,⟨(R u93 Z1281 93),(R Z4879 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,(R (R Z5491 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2847,(R (R Z6371 u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4128 u78 78) u84 84),(R (R Z7543 u40 40) u104 104),(R u12 Z567 12)⟩,⟨(R u12 Z1421 12),(R Z5139 u78 78),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2333 45),(R (R Z5647 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3048 u124 124),Z6550,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z883,Z4326,(R (R Z7708 u40 40) u104 104),Z883⟩,⟨(R u93 Z1592 93),Z5242,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),(R (R Z5847 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3306,Z6803,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,Z6845,(R u65 Z26 65)⟩,⟨Z980,(R (R Z4460 u60 60) u124 124),(R (R Z7771 u40 40) u104 104),Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z5960,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,(R (R Z7147 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1170,(R (R Z4728 u60 60) u124 124),Z1170,Z1170⟩,⟨(R Z1974 u104 104),(R Z5404 u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2769,(R Z6188 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3830,(R (R Z7362 u40 40) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1345,(R Z5071 u78 78),Z1345,Z1345⟩,⟨Z2235,Z5537,Z2235,Z2235⟩,⟨(R u113 Z2921 113),(R (R Z6418 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4174 u78 78),(R (R Z7589 u40 40) u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5171 u78 78) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),(R Z5731 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3198,(R (R Z6614 u40 40) u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,Z6872,(R u1 Z43 1)⟩,⟨Z1000,Z4552,(R (R Z7799 u40 40) u104 104),Z1000⟩,⟨(R Z1761 u100 100),(R (R Z5317 u84 84) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2605 113),(R (R Z6000 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z277,Z3672,Z7206,Z277⟩,⟨Z1200,(R Z4784 u84 84),Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z5426,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2786,Z6240,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z475 12),Z3879,(R Z7489 u88 88),(R u12 Z475 12)⟩,⟨Z1375,(R Z5089 u78 78),Z1375,Z1375⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z5566,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z2979,(R Z6468 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z776,Z4219,Z7632,Z776⟩,⟨(R u29 Z1501 29),(R Z5192 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2482 u104 104),(R (R (R Z5776 u60 60) u100 100) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3245,Z6688,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,Z6986,(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),(R Z4627 u103 103),Z7832,(R u93 Z1083 93)⟩,⟨Z1820,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1820,Z1820⟩,⟨(R Z2654 u60 60),Z6062,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z320,Z3733,Z7242,Z320⟩,⟨Z1217,Z4822,Z1217,Z1217⟩,⟨Z2176,Z5463,Z2176,Z2176⟩,⟨Z2822,Z6288,Z2822,Z2822⟩⟩,⟨⟨Z538,Z4008,(R Z7510 u88 88),Z538⟩,⟨Z1407,(R (R (R Z5112 u60 60) u78 78) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z5603,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3020 u60 60),Z6520,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R Z4258 u84 84),(R Z7675 u88 88),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u29 Z1557 29),Z5213,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),(R Z5824 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3279,(R (R Z6771 u40 40) u104 104),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,Z7082,(R u65 Z130 65)⟩,⟨Z1140,Z4691,Z1140,Z1140⟩,⟨Z1924,(R (R (R (R Z5379 u60 60) u84 84) u100 100) u124 124),Z1924,Z1924⟩,⟨Z2734,(R Z6124 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R Z352 u103 103),Z3794,Z7281,(R Z352 u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z4891 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R (R Z5500 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2858,Z6380,Z2858,Z2858⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R Z4136 u78 78),Z7547,(R u16 (R u12 Z571 12) 16)⟩,⟨(R u12 Z1430 12),(R Z5143 u78 78),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2337 45),Z5658,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,(R (R Z6572 u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z908,Z4344,Z7712,Z908⟩,⟨Z1606,Z5254,Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R (R Z5860 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3313 u124 124),Z6807,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3318,Z6816,(R u1 Z7 1)⟩,⟨(R Z930 u84 84),(R (R Z4360 u60 60) u124 124),(R (R Z7741 u40 40) u104 104),(R Z930 u84 84)⟩,⟨Z1628,Z5264,Z1628,Z1628⟩,⟨(R u49 Z2530 49),Z5865,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3572,(R (R Z7099 u40 40) u104 104),(R u12 Z161 12)⟩,⟨(R Z1145 u88 88),(R (R Z4709 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1946 u40 40),(R Z5388 u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2748,(R (R Z6138 u40 40) u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u16 Z358 16),Z3811,(R (R Z7312 u40 40) u104 104),(R u16 Z358 16)⟩,⟨Z1322,(R (R Z4902 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2217,(R (R Z5507 u60 60) u124 124),Z2217,Z2217⟩,⟨Z2868,Z6392,Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z4148 u78 78),(R (R (R Z7570 u40 40) u88 88) u104 104),(R u16 (R u12 Z576 12) 16)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R (R Z5154 u60 60) u78 78) u100 100) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2358 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6584,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,(R (R Z6856 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z988,(R Z4522 u103 103),Z7776,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5304 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z5976,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z256,Z3620,Z7154,Z256⟩,⟨Z1186,(R Z4755 u78 78),Z1186,Z1186⟩,⟨(R Z1999 u40 40),(R Z5411 u84 84),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2775,Z6198,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R (R Z7371 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1354,(R (R Z5077 u78 78) u84 84),Z1354,Z1354⟩,⟨Z2242,(R (R (R Z5548 u60 60) u100 100) u124 124),Z2242,Z2242⟩,⟨Z2942,Z6432,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4183 u78 78),(R (R Z7606 u40 40) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5178 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3208,(R (R Z6624 u40 40) u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,Z6948,(R u65 Z64 65)⟩,⟨Z1005,(R (R (R Z4580 u60 60) u100 100) u124 124),(R (R Z7805 u40 40) u104 104),Z1005⟩,⟨Z1782,(R Z5322 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2616 113),Z6014,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,Z3683,Z7212,Z292⟩,⟨Z1206,(R Z4797 u84 84),Z1206,Z1206⟩,⟨Z2151,(R Z5435 u103 103),Z2151,Z2151⟩,⟨Z2797,Z6254,Z2797,Z2797⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3884,Z7497,(R (R Z507 u76 76) u78 78)⟩,⟨Z1383,(R Z5097 u78 78),Z1383,Z1383⟩,⟨(R u45 Z2299 45),Z5576,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2992,(R Z6480 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4231,(R (R (R Z7652 u40 40) u88 88) u104 104),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u29 Z1508 29),(R (R Z5198 u84 84) u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z5787 u60 60) u100 100) u124 124),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3260,Z6735,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,(R (R Z7009 u40 40) u104 104),(R u1 Z103 1)⟩,⟨Z1108,(R Z4647 u103 103),Z1108,Z1108⟩,⟨Z1828,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1828,Z1828⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z6078,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z329,Z3756,(R (R Z7257 u40 40) u104 104),Z329⟩,⟨Z1224,(R (R Z4846 u60 60) u124 124),Z1224,Z1224⟩,⟨Z2184,Z5475,Z2184,Z2184⟩,⟨(R Z2836 u103 103),Z6358,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z557,(R (R Z4040 u60 60) u124 124),Z7517,Z557⟩,⟨Z1412,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3038,Z6534,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4296 u84 84),(R Z7684 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),Z5226,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),(R Z5830 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3293,Z6793,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R Z6826 u88 88),(R u65 Z19 65)⟩,⟨Z934,(R Z4392 u103 103),(R (R Z7745 u40 40) u104 104),Z934⟩,⟨(R Z1654 u88 88),Z5280,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2550 113),(R (R Z5869 u60 60) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3578,(R Z7111 u88 88),(R (R Z190 u84 84) u100 100)⟩,⟨Z1149,Z4714,Z1149,Z1149⟩,⟨Z1960,(R (R Z5395 u84 84) u103 103),Z1960,Z1960⟩,⟨Z2756,Z6156,Z2756,Z2756⟩⟩,⟨⟨Z365,Z3818,Z7323,Z365⟩,⟨Z1330,(R Z5060 u78 78),Z1330,Z1330⟩,⟨Z2221,Z5525,Z2221,Z2221⟩,⟨(R Z2888 u88 88),(R Z6404 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4159 u78 78) u103 103),(R Z7574 u88 88),(R u12 Z580 12)⟩,⟨(R u29 Z1470 29),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2381 u78 78),(R Z5712 u100 100),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3171,Z6596,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3382,(R (R Z6860 u40 40) u104 104),(R u1 Z36 1)⟩,⟨Z993,Z4534,Z7785,Z993⟩,⟨Z1736,Z5309,Z1736,Z1736⟩,⟨(R u49 Z2588 49),(R Z5984 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z265,Z3639,Z7172,Z265⟩,⟨Z1193,(R Z4763 u78 78),Z1193,Z1193⟩,⟨Z2083,(R (R (R Z5415 u60 60) u84 84) u124 124),Z2083,Z2083⟩,⟨Z2779,Z6210,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R (R Z7375 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1358,(R (R Z5082 u78 78) u84 84),Z1358,Z1358⟩,⟨(R u12 Z2249 12),Z5558,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2964,(R Z6450 u88 88),Z2964,Z2964⟩⟩,⟨⟨(R u16 Z729 16),(R Z4190 u84 84),(R (R Z7611 u40 40) u104 104),(R u16 Z729 16)⟩,⟨(R u93 Z1494 93),(R Z5185 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z5748,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3228,Z6644,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3471,(R Z6971 u88 88),(R u65 Z68 65)⟩,⟨Z1009,Z4595,(R (R Z7810 u40 40) u104 104),Z1009⟩,⟨Z1791,(R Z5326 u84 84),Z1791,Z1791⟩,⟨Z2644,Z6030,Z2644,Z2644⟩⟩,⟨⟨(R Z297 u78 78),Z3707,Z7223,(R Z297 u78 78)⟩,⟨Z1210,Z4809,Z1210,Z1210⟩,⟨Z2159,Z5443,Z2159,Z2159⟩,⟨Z2809,(R (R Z6264 u40 40) u104 104),Z2809,Z2809⟩⟩,⟨⟨Z512,(R Z3978 u78 78),(R Z7501 u88 88),Z512⟩,⟨Z1389,(R Z5103 u78 78),Z1389,Z1389⟩,⟨(R u109 Z2313 109),Z5580,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2996 u124 124),Z6498,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4243 u60 60) u124 124),(R (R (R Z7663 u40 40) u88 88) u104 104),(R u16 Z787 16)⟩,⟨(R u93 Z1528 93),(R Z5203 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2494 49),(R (R Z5808 u60 60) u124 124),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3266,(R Z6752 u88 88),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,(R (R Z7015 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z1116,(R (R Z4664 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1838,(R Z5358 u84 84),Z1838,Z1838⟩,⟨(R u49 Z2687 49),Z6102,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z340,Z3763,(R (R Z7267 u40 40) u104 104),Z340⟩,⟨Z1254,Z4872,Z1254,Z1254⟩,⟨Z2188,(R Z5483 u103 103),Z2188,Z2188⟩,⟨Z2840,Z6368,Z2840,Z2840⟩⟩,⟨⟨(R Z562 u76 76),Z4048,(R (R Z7540 u40 40) u104 104),(R Z562 u76 76)⟩,⟨(R u12 Z1416 12),(R Z5133 u78 78),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2330 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3045,Z6542,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4304 u60 60) u84 84) u124 124),(R (R Z7705 u40 40) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3300,(R (R Z6798 u40 40) u104 104),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,Z6833,(R u65 Z23 65)⟩,⟨Z960,Z4418,Z7762,Z960⟩,⟨(R (R Z1658 u80 80) u88 88),Z5284,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R (R Z5922 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3591,(R (R Z7137 u40 40) u104 104),(R u1 Z195 1)⟩,⟨Z1158,(R (R Z4724 u60 60) u124 124),Z1158,Z1158⟩,⟨(R Z1971 u104 104),(R (R (R Z5400 u60 60) u84 84) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2763,Z6180,Z2763,Z2763⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3826,Z7349,(R (R Z400 u80 80) u88 88)⟩,⟨Z1337,(R Z5068 u78 78),Z1337,Z1337⟩,⟨Z2225,Z5531,Z2225,Z2225⟩,⟨(R (R Z2892 u88 88) u104 104),Z6412,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R Z4168 u78 78),(R (R Z7580 u40 40) u104 104),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u29 Z1477 29),(R (R Z5168 u78 78) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),(R Z5727 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3182,(R (R Z6608 u40 40) u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3403,Z6865,(R u1 Z40 1)⟩,⟨Z997,(R (R Z4543 u60 60) u124 124),Z7796,Z997⟩,⟨Z1757,(R Z5314 u84 84),Z1757,Z1757⟩,⟨(R u113 Z2602 113),Z5994,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z271,Z3645,Z7202,Z271⟩,⟨(R Z1197 u88 88),Z4770,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2110 109),Z5422,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2783,Z6224,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z462 12),Z3876,Z7386,(R u12 Z462 12)⟩,⟨Z1369,(R (R Z5086 u78 78) u84 84),Z1369,Z1369⟩,⟨(R u12 Z2260 12),(R Z5562 u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2970 u60 60),(R Z6460 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4198,Z7621,(R Z772 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5189 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2456 u40 40),Z5752,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3235,Z6660,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z87,Z3495,(R Z6979 u88 88),Z87⟩,⟨(R u93 Z1076 93),Z4615,(R (R Z7816 u40 40) u104 104),(R u93 Z1076 93)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5332 u84 84) u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2651,(R Z6054 u88 88),Z2651,Z2651⟩⟩,⟨⟨Z308,Z3719,(R Z7234 u88 88),Z308⟩,⟨Z1214,(R Z4816 u100 100),Z1214,Z1214⟩,⟨Z2173,Z5459,Z2173,Z2173⟩,⟨Z2817,Z6278,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z519 12),Z3992,(R Z7507 u88 88),(R u12 Z519 12)⟩,⟨Z1395,(R Z5109 u78 78),Z1395,Z1395⟩,⟨(R u109 Z2317 109),Z5593,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3011,Z6508,Z3011,Z3011⟩⟩,⟨⟨(R u16 Z791 16),(R Z4253 u84 84),(R Z7668 u88 88),(R u16 Z791 16)⟩,⟨(R u93 Z1535 93),Z5208,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R (R Z5815 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3273,Z6765,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,Z7028,(R u65 Z127 65)⟩,⟨Z1128,(R (R Z4683 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u109 Z1905 109),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z6118,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3773,Z7272,(R Z349 u103 103)⟩,⟨(R u93 Z1286 93),(R (R (R Z4880 u60 60) u103 103) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,Z5494,Z2199,Z2199⟩,⟨Z2851,(R (R Z6372 u40 40) u104 104),Z2851,Z2851⟩⟩,⟨⟨(R u12 Z568 12),(R Z4130 u78 78),(R (R Z7544 u40 40) u104 104),(R u12 Z568 12)⟩,⟨Z1424,(R (R Z5140 u78 78) u103 103),Z1424,Z1424⟩,⟨(R u45 Z2334 45),(R (R Z5650 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3049 u124 124),Z6554,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z894,Z4333,(R (R Z7709 u40 40) u104 104),Z894⟩,⟨(R u93 Z1593 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R (R Z5854 u60 60) u124 124),Z2522,Z2522⟩,⟨Z3310,Z6804,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,Z6846,(R u65 Z27 65)⟩,⟨(R Z983 u84 84),(R (R Z4502 u60 60) u124 124),(R (R Z7772 u40 40) u104 104),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5291 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z5962,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3596,(R (R Z7148 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1171,Z4731,Z1171,Z1171⟩,⟨Z1975,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1975,Z1975⟩,⟨Z2770,Z6190,Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3843,Z7364,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1347,(R (R Z5073 u78 78) u84 84),Z1347,Z1347⟩,⟨Z2236,Z5538,Z2236,Z2236⟩,⟨(R u113 Z2927 113),(R (R Z6420 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4176 u78 78),Z7596,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),(R Z5172 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),(R (R Z5735 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3199,(R (R Z6616 u40 40) u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,Z6873,(R u1 Z44 1)⟩,⟨Z1001,(R Z4556 u100 100),(R (R Z7801 u40 40) u104 104),Z1001⟩,⟨(R Z1762 u100 100),(R Z5318 u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2612 113),Z6004,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z3675,(R (R Z7207 u40 40) u104 104),Z283⟩,⟨Z1202,(R Z4785 u84 84),Z1202,Z1202⟩,⟨(R u109 Z2122 109),Z5427,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z6242,Z2787,Z2787⟩⟩,⟨⟨Z478,Z3880,Z7490,Z478⟩,⟨Z1377,(R Z5090 u78 78),Z1377,Z1377⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z5569 u60 60) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z2982,(R Z6470 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z4222 u103 103),(R (R (R Z7635 u40 40) u88 88) u104 104),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u29 Z1504 29),(R Z5193 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z5779 u100 100),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3254,Z6696,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3501,Z6987,(R u1 Z92 1)⟩,⟨Z1091,(R Z4635 u103 103),Z7845,Z1091⟩,⟨Z1821,(R Z5341 u84 84),Z1821,Z1821⟩,⟨(R (R Z2675 u100 100) u124 124),Z6064,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z321,Z3735,Z7243,Z321⟩,⟨Z1218,(R (R Z4823 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2177,(R Z5466 u100 100),Z2177,Z2177⟩,⟨Z2828,Z6350,Z2828,Z2828⟩⟩,⟨⟨Z550,(R Z4018 u103 103),(R Z7511 u88 88),Z550⟩,⟨Z1408,(R Z5113 u78 78),Z1408,Z1408⟩,⟨(R u109 Z2321 109),(R (R Z5605 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3021 u60 60),Z6522,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R Z4260 u84 84),(R Z7676 u88 88),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u29 Z1564 29),Z5217,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3280,Z6772,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z139,Z3547,(R Z7083 u88 88),Z139⟩,⟨Z1141,(R (R Z4698 u60 60) u124 124),Z1141,Z1141⟩,⟨Z1930,(R (R Z5381 u84 84) u100 100),Z1930,Z1930⟩,⟨Z2737,Z6126,Z2737,Z2737⟩⟩,⟨⟨Z353,Z3795,Z7284,Z353⟩,⟨Z1304,(R (R Z4895 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2210,Z5501,Z2210,Z2210⟩,⟨(R Z2861 u40 40),Z6382,(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R Z4140 u78 78),Z7552,(R u16 (R u12 Z572 12) 16)⟩,⟨(R Z1435 u60 60),(R Z5144 u78 78),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2338 45),(R (R Z5660 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6574,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z926,Z4352,Z7714,Z926⟩,⟨(R u16 Z1623 16),(R (R Z5255 u60 60) u124 124),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2526 49),(R (R Z5861 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3314,(R (R Z6810 u40 40) u104 104),Z3314,Z3314⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30242 ok30242)
