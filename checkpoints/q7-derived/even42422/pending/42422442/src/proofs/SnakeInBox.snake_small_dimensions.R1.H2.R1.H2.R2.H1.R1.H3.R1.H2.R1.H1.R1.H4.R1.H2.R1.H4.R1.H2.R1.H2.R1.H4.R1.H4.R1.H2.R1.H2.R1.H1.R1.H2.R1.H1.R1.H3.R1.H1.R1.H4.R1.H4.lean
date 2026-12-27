import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s31328 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473789) (lf 7305739406784581795878) (lf 155653)) (node (lf 99517413499013) (lf 7527136356769936703512) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238511067168) (lf 1130534357481406472) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15638257863) (lf 882780298319101960) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499207) (lf 14228414548) (lf 1153056757825585222) (lf 110510650499207)) (node (lf 1062952877763674276) (lf 123157516910646) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044945627757707400) (lf 882790749182656534) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389566549) (lf 1062926485121531916) (lf 8389566549) (lf 8389566549))) (node (node (lf 26940249612297) (lf 918844288233209928) (lf 26940249612297) (lf 26940249612297)) (node (lf 134702859460757) (lf 7084333445201925619756) (lf 134702859460757) (lf 134702859460757)) (node (lf 7986667543) (lf 140754334040102) (lf 7986667543) (lf 7986667543)) (node (lf 141304157438144) (lf 7231952420594004721684) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 7895918115861830975622) (lf 7379517363785671557136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 864791189248278582) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353229) (lf 1108015258624950299) (lf 16980353229) (lf 16980353229)) (node (lf 3440955) (lf 140749836845088) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 774708755769425936) (lf 882806686598234160) (lf 1597587)) (node (lf 1035927981061849222) (lf 94568603549726) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 1130512367516958732) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 1153029265873731592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 864780749256523806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 116561923440716) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758931085) (lf 16844718112) (lf 13758931085) (lf 13758931085)) (node (lf 974963) (lf 9076861010750892507148) (lf 974963) (lf 974963))) (node (node (lf 14161207443) (lf 6715299469142098378768) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 918828887218683948) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167561) (lf 138005219033136) (lf 5839167561) (lf 5839167561)) (node (lf 3195149) (lf 140747554947094) (lf 3195149) (lf 3195149))) (node (node (lf 2214797321) (lf 9298167898639304491024) (lf 2214797321) (lf 2214797321)) (node (lf 2056381) (lf 7896107289032050409536) (lf 2056381) (lf 2056381)) (node (lf 17248821471) (lf 8559919828922833928200) (lf 17248821471) (lf 17248821471)) (node (lf 3342661) (lf 1108019656671526944) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 864780748853870616) (lf 1108013059601662000) (lf 11074117765)) (node (lf 7046897701) (lf 109962706092076) (lf 7046897701) (lf 7046897701)) (node (lf 1630279) (lf 882790748645785614) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 639588116121894924) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401540) (lf 1135001675037114412) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416622097) (lf 7379472335485979164702) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679505) (lf 137999715532836) (lf 1679505) (lf 1679505)) (node (lf 974953) (lf 6125057700878335901710) (lf 974953) (lf 974953))) (node (node (lf 117110136316053) (lf 9664315408) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 8264961095818015064110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 1130512371275055172) (lf 778333) (lf 778333)) (node (lf 3277079) (lf 747687700647411744) (lf 3277079) (lf 3277079))) (node (node (lf 1269899) (lf 6641539518842936737816) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 954875276826361932) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 1152999579059339272) (lf 1925315) (lf 1925315)) (node (lf 3211609) (lf 1098968476816900132) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9076861034940148318264) (lf 9597689991)) (node (lf 26941055131685) (lf 138550143057966) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528713) (lf 891797948303196180) (lf 4899528713) (lf 4899528713)) (node (lf 1958125) (lf 1062926485121400844) (lf 1958125) (lf 1958125))) (node (node (lf 6420178585566483398790) (lf 954863187500105782) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864357) (lf 7896026205547059920926) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852433429) (lf 137999849750566) (lf 7852433429) (lf 7852433429)) (node (lf 141304224719069) (lf 9076861011850404134926) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 87421443301523) (lf 7379472327789397770256) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543157) (lf 7896026217641687826484) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 1130537660177088582) (lf 1728667) (lf 1728667)) (node (lf 3440941) (lf 1107976775717404704) (lf 3440941) (lf 3440941))) (node (node (lf 53328528793617) (lf 7084333434206809341976) (lf 53328528793617) (lf 53328528793617)) (node (lf 4228243487) (lf 738675560167014408) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 6125057697579801018376) (lf 15638241445) (lf 15638241445)) (node (lf 3244397) (lf 8707908128071660404772) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1153022670817132582) (lf 1138821)) (node (lf 1026915284114751620) (lf 7822320290746845429784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115624304824) (lf 1130538755527983112) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911015) (lf 1098953083654111240) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370117) (lf 14362894422) (lf 9076870070726705397868) (lf 110511187370117)) (node (lf 1062952877763625100) (lf 12885540928) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 1130531059885998102) (lf 13758980235) (lf 13758980235)) (node (lf 139104664576181) (lf 8707691942095406694412) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10035244966473436856328) (lf 1135017070347386952) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 9002857885867424759956) (lf 8264925065921484406828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 138001863180336) (lf 135804116164807) (lf 135804116164807)) (node (lf 3219847) (lf 9076626827968315326484) (lf 3219847) (lf 3219847))) (node (node (lf 7896026205551422750854) (lf 9297978747454954586128) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 8265042165009354391606) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 1108016360619688046) (lf 6510338079) (lf 6510338079)) (node (lf 3350935) (lf 140750642249760) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 878307490117713936) (lf 1107986671322202160) (lf 4630585349)) (node (lf 2617548809) (lf 105563719991326) (lf 2617548809) (lf 2617548809)) (node (lf 46734412161093) (lf 1130533258238197772) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162339885) (lf 1153030365385375752) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 9887652990688889487364) (lf 1134996726899245086) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 14227767374) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 127553751547936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986667575) (lf 666610812324053006) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122323) (lf 7822104113566684741648) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957927) (lf 1008900880974069804) (lf 101717107957927) (lf 101717107957927)) (node (lf 794711) (lf 1130511270958104632) (lf 794711) (lf 794711)) (node (lf 3162383) (lf 9076536757075279380502) (lf 3162383) (lf 3162383))) (node (node (lf 101715094462613) (lf 98966247473176) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056383) (lf 963875879145553984) (lf 2056383) (lf 2056383)) (node (lf 843811) (lf 1152998479547695112) (lf 843811) (lf 843811)) (node (lf 3260743) (lf 6789149506826970382372) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 954870333587488792) (lf 140753461166128) (lf 13221798021)) (node (lf 7046832137) (lf 117659287601196) (lf 7046832137) (lf 7046832137)) (node (lf 98531217821735768159698950) (lf 1130531059349127182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127590573) (lf 8707502790911056789516) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863553039) (lf 954870335063883822) (lf 43433863553039) (lf 43433863553039)) (node (lf 4362477585) (lf 6715398556030482104350) (lf 4362477585) (lf 4362477585)) (node (lf 1843345) (lf 1130512369127571492) (lf 1843345) (lf 1843345)) (node (lf 860217) (lf 8560036925811680657422) (lf 860217) (lf 860217))) (node (node (lf 954862087250813074) (lf 138548129792016) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653868811560468630) (lf 7896071250339426730030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1130533261996294212) (lf 680011) (lf 680011)) (node (lf 3473695) (lf 1044925280483049504) (lf 3473695) (lf 3473695))) (node (node (lf 86441664369572614550798350) (lf 7526983234382605828120) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980123837) (lf 1135030259721961550) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 8559964864919107715080) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490139) (lf 8560118002699601379364) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10134610055) (lf 12885450816) (lf 8707755023276515573828) (lf 10134610055)) (node (lf 26941055082509) (lf 112162266251316) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 1062934734143586324) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248919785) (lf 6789140486433576091660) (lf 17248919785) (lf 17248919785))) (node (node (lf 783713206245908614) (lf 1008913531129298998) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025198314593337364) (lf 900806792127774750) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206597) (lf 1130511269750145062) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445872513900345000124) (lf 81367081943060) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100615985504407) (lf 7084333429808762830864) (lf 100615985504407) (lf 100615985504407)) (node (lf 466997) (lf 7822284277342989189172) (lf 466997) (lf 466997)) (node (lf 1810525) (lf 1062977065811017832) (lf 1810525) (lf 1810525)) (node (lf 3457327) (lf 108856349163552) (lf 3457327) (lf 3457327))) (node (node (lf 53330676293657) (lf 8264925054926368129048) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 85221278351368) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 8560027915313891016712) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 9003074047650059616292) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 8707908129171172032550) (lf 1138823)) (node (lf 3691372583) (lf 954846689524039704) (lf 3691372583) (lf 3691372583)) (node (lf 140750441922744) (lf 85221546655756) (lf 140750441922744) (lf 140750441922744)) (node (lf 9076870068535266164902) (lf 7305739390291907379208) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900799099506311300) (lf 15033983072) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026184060943) (lf 138551351017536) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 1130537656955863062) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664330421) (lf 9076680866765797359628) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731940489) (lf 1135023665269669972) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 8264952087519248678956) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 138004279394352) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 9076861015148939018260) (lf 3449251) (lf 3449251))) (node (node (lf 1677910037) (lf 7896071233846752313360) (lf 1677910037) (lf 1677910037)) (node (lf 516139) (lf 963870381587415094) (lf 516139) (lf 516139)) (node (lf 778319) (lf 5534653800828964536328) (lf 778319) (lf 778319)) (node (lf 3506497) (lf 140750776483872) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 1135014318145765392) (lf 1098986069003108400) (lf 2483200005)) (node (lf 7046832167) (lf 116558836432926) (lf 7046832167) (lf 7046832167)) (node (lf 117111478853765) (lf 137998239006734) (lf 117111478853765) (lf 117111478853765)) (node (lf 13429788191944845393964) (lf 9003074032256896827400) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 95117487743109) (lf 819749701120606252) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260750) (lf 117661971955796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322920488879339945998) (lf 138004682096672) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 135805928259798) (lf 828740400520101902) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10182981059645284720658) (lf 86871082516496) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 105015777091735) (lf 8265105209906579554348) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510256201) (lf 1130531062167699512) (lf 6510256201) (lf 6510256201)) (node (lf 3408145) (lf 1107967979624464406) (lf 3408145) (lf 3408145))) (node (node (lf 84122707067016) (lf 112160387203096) (lf 84122707067016) (lf 84122707067016)) (node (lf 1400987) (lf 8265105220901695832128) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 639585917098639368) (lf 1990885) (lf 1990885)) (node (lf 3457357) (lf 9002758795676143108132) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617319431) (lf 13087522846) (lf 7305793459875714990136) (lf 2617319431)) (node (lf 1400875) (lf 100067235512366) (lf 1400875) (lf 1400875)) (node (lf 1035937878814244998) (lf 1107970730014720014) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590043142) (lf 864790095440904244) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12148170899) (lf 7822203200455068467230) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 1130533259848810532) (lf 16309199059) (lf 16309199059)) (node (lf 2056427) (lf 1062927584633159694) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 6715326490739862650896) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 8265042160611307880494) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 140750642962500) (lf 2056413) (lf 2056413)) (node (lf 3227941) (lf 1107975676205760544) (lf 3227941) (lf 3227941))) (node (node (lf 999886538786652302) (lf 9297870665461944008728) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 698134917183275016) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 74770012176392) (lf 7852630117) (lf 7852630117)) (node (lf 3473761) (lf 1153022670682914852) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355901063) (lf 13423370312) (lf 9076861041537218084932) (lf 13355901063)) (node (lf 59926403915789) (lf 123157382692916) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 738675561106538518) (lf 110514274869385) (lf 110514274869385)) (node (lf 140753462198504) (lf 1153011673955860492) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 18143082831885) (lf 918841539252813888) (lf 18143082831885) (lf 18143082831885)) (node (lf 134702591025331) (lf 963857187447881758) (lf 134702591025331) (lf 134702591025331)) (node (lf 990909030104334484) (lf 1130531060959739942) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 210014640652350) (lf 140747420729364) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118209782161559) (lf 8264925050528321617936) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543129) (lf 8265042163909842763828) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 1099005862830047336) (lf 6241820749) (lf 6241820749)) (node (lf 3391797) (lf 134148203610144) (lf 3391797) (lf 3391797))) (node (node (lf 319523) (lf 810731501045317656) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 882790748243132424) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 747672308155727880) (lf 7047274567) (lf 7047274567)) (node (lf 3424633) (lf 1153055656032239652) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204363) (lf 684626312694005776) (lf 9076861025044543668262) (lf 1204363)) (node (lf 127005338427527) (lf 8265096191712208519192) (lf 127005338427527) (lf 127005338427527)) (node (lf 581699) (lf 85221546786828) (lf 581699) (lf 581699)) (node (lf 128108541542600) (lf 7305793433487435923464) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1006739467) (lf 774708756708950046) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 117661166649416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980237) (lf 137999715434528) (lf 13758980237) (lf 13758980237)) (node (lf 1135041812513849524) (lf 1153030365653811212) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10134659219) (lf 5829855753602429288464) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 8264961094718503436332) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108003719927611542) (lf 138004682096688) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 891795194289324054) (lf 3178761) (lf 3178761))) (node (node (lf 31338296188949) (lf 954842291477528592) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564861) (lf 9298122883533751631926) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 630578717843881992) (lf 15101321375) (lf 15101321375)) (node (lf 3195205) (lf 1108015258624950304) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 774708756306296856) (lf 1107994367903711280) (lf 10000343173)) (node (lf 3825606693) (lf 95669054717996) (lf 3825606693) (lf 3825606693)) (node (lf 7822338331541218279556) (lf 85221681004558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104127639757) (lf 5534662810227242549260) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918813498284261508) (lf 918828892922937388) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416622125) (lf 138552827412566) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679561) (lf 17181925408) (lf 1679561) (lf 1679561)) (node (lf 135805122822326) (lf 1062927584633028622) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 117108257235091) (lf 100065222246416) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669463) (lf 8264952088618760306734) (lf 135802102669463) (lf 135802102669463)) (node (lf 794697) (lf 1130537659237564472) (lf 794697) (lf 794697)) (node (lf 3195157) (lf 9076843001849941131286) (lf 3195157) (lf 3195157))) (node (node (lf 101165338624136) (lf 123155503644696) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362575925) (lf 7896161336625625464904) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 8559928836122088685576) (lf 1990887) (lf 1990887)) (node (lf 3457359) (lf 882795691481890852) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764852231) (lf 11677491246) (lf 8560181064089500958776) (lf 4764852231)) (node (lf 15772000427) (lf 11677581358) (lf 15772000427) (lf 15772000427)) (node (lf 4899528773) (lf 738675560972320788) (lf 4899528773) (lf 4899528773)) (node (lf 16040911023) (lf 76969035431948) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387271) (lf 1135014320561684532) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308920467) (lf 7896017198347805163550) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 1107975678689460260) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1711436585662906428) (lf 8560172033800502018062) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 47832447049751) (lf 8264852992934283558928) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 963865983540903982) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 1062958374113345606) (lf 2056415) (lf 2056415)) (node (lf 3375401) (lf 1044926379994693664) (lf 3375401) (lf 3375401))) (node (node (lf 18144022437905) (lf 7084324427007554584600) (lf 18144022437905) (lf 18144022437905)) (node (lf 532543) (lf 698139315229851656) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 1044909887320227848) (lf 6778560549) (lf 6778560549)) (node (lf 3162467) (lf 8560181053094384680996) (lf 3162467) (lf 3162467)))) (node (node (node (lf 40133852274697) (lf 13691805772) (lf 9076843028238220197958) (lf 40133852274697)) (node (lf 95119232770189) (lf 112162400469046) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012101) (lf 85222217875478) (lf 15638012101) (lf 15638012101)) (node (lf 16443662547) (lf 1153012773467504652) (lf 16443662547) (lf 16443662547))) (node (node (lf 26940249612303) (lf 963877535526600768) (lf 26940249612303) (lf 26940249612303)) (node (lf 134702859493557) (lf 9298113863140357341214) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098999269653250196) (lf 1130534359494672422) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249050849) (lf 8560027921910960783380) (lf 17249050849) (lf 17249050849))) (node (node (lf 100615985488007) (lf 7822230214356251344912) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 1008905279020580916) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305037) (lf 140754334580840) (lf 15101305037) (lf 15101305037)) (node (lf 3424567) (lf 1044936275599491104) (lf 3424567) (lf 3424567))) (node (node (lf 1466531) (lf 819738700300075032) (lf 1466531) (lf 1466531)) (node (lf 96716463925156082222497824) (lf 1044920334828765192) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7986798663) (lf 8707610875103090622472) (lf 7986798663) (lf 7986798663)) (node (lf 3375485) (lf 1062940778772693030) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155659) (lf 3506557) (lf 8560118003799113007142) (lf 155659)) (node (lf 125906229502117) (lf 864774696573861912) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208974138999439392) (lf 1098963530357309448) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15638257831) (lf 891787497708060680) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370119) (lf 14227767363) (lf 9076861061328427384936) (lf 110511187370119)) (node (lf 1062944631225090188) (lf 138550679928886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 891797948437413910) (lf 1663051) (lf 1663051)) (node (lf 8389566517) (lf 1098955282677366796) (lf 8389566517) (lf 8389566517))) (node (node (lf 10035172900632860393480) (lf 954873085252239432) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702322458773) (lf 7527055302971760164908) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 101165472088112) (lf 65426781003847) (lf 65426781003847)) (node (lf 3162371) (lf 7305739396888977145876) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551489900690) (lf 819734302253563920) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717040857240) (lf 7896071254737473241142) (lf 101717040857240) (lf 101717040857240)) (node (lf 1826911) (lf 1108015261108060268) (lf 1826911) (lf 1826911)) (node (lf 3473723) (lf 891820483057057824) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 774698305241579536) (lf 1044936275599491120) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 95668115193886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 1044920335097200652) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 8560181037701221892104) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 878307491057238046) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 117661435084876) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480269) (lf 101165472088096) (lf 15906480269) (lf 15906480269)) (node (lf 974951) (lf 1153051256375050252) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 7084234350616960499728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 7896125292435443646508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712789) (lf 17181138992) (lf 712789) (lf 712789)) (node (lf 3244301) (lf 738672805482364950) (lf 3244301) (lf 3244301))) (node (node (lf 3825475609) (lf 86871619387416) (lf 3825475609) (lf 3825475609)) (node (lf 1564851) (lf 7896125303430559924288) (lf 1564851) (lf 1564851)) (node (lf 17248821469) (lf 8707493781512778776584) (lf 17248821469) (lf 17248821469)) (node (lf 3162439) (lf 140753863868448) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 878307490654584856) (lf 140753058463792) (lf 13221601413)) (node (lf 7046733833) (lf 112161729380396) (lf 7046733833) (lf 7046733833)) (node (lf 47834058006599) (lf 891797947900542990) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484301) (lf 7231763265011608305676) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 810743601377476654) (lf 1171471) (lf 1171471)) (node (lf 4362477613) (lf 7527046288075924013086) (lf 4362477613) (lf 4362477613)) (node (lf 1843401) (lf 828752501791981604) (lf 1843401) (lf 1843401)) (node (lf 974905) (lf 738668407435853838) (lf 974905) (lf 974905))) (node (node (lf 117110136283269) (lf 116557896908816) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 7527136368864564609070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 1044942876092203076) (lf 761931) (lf 761931)) (node (lf 3359007) (lf 90163174998048) (lf 3359007) (lf 3359007))) (node (node (lf 1302559) (lf 6715326495137909162008) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 9298113888429124780108) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 666607513789169672) (lf 1925283) (lf 1925283)) (node (lf 3359067) (lf 1107975676205858852) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134560903) (lf 12214362166) (lf 9076897063737167347768) (lf 10134560903)) (node (lf 26941055131661) (lf 100067638165556) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 1130512368053829652) (lf 57729259986953) (lf 57729259986953)) (node (lf 17248936169) (lf 140746883858444) (lf 17248936169) (lf 17248936169))) (node (node (lf 711647915559436422) (lf 963870386754863158) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325255864341) (lf 8264961087021922041886) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 828753601303609382) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224719037) (lf 1153052356020912142) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 100615582834835) (lf 774698305979777040) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953542169) (lf 8264961099116549947444) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056395) (lf 1107994370387132486) (lf 2056395) (lf 2056395)) (node (lf 3457325) (lf 140748628738080) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293663) (lf 7379481339386699038744) (lf 53330676293663) (lf 53330676293663)) (node (lf 516143) (lf 1130493675550572552) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 738665108900970504) (lf 16443613413) (lf 16443613413)) (node (lf 3309933) (lf 9003056033251550101540) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 7305793449980110340134) (lf 1204357)) (node (lf 1026919682161262724) (lf 8265042148516679974936) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1153027620231151800) (lf 140747891343368) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 1107960283043069960) (lf 16577781959) (lf 16577781959))) (node (node (lf 110511187435657) (lf 15033172003) (lf 9076897092324469669996) (lf 110511187435657)) (node (lf 1433647) (lf 116561118134336) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 1062934734277804054) (lf 15772246155) (lf 15772246155)) (node (lf 134706483601589) (lf 9002839847275296391180) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724190736521) (lf 117660831105102) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 9297942734051098345516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 108862053597232) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227907) (lf 8560172037099036901396) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 7379562399781945344016) (lf 1253401) (lf 1253401)) (node (lf 499763) (lf 918834384776822838) (lf 499763) (lf 499763)) (node (lf 6376054863) (lf 1130538762775740532) (lf 6376054863) (lf 6376054863)) (node (lf 3375425) (lf 1044943972181000224) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 954870333050617872) (lf 140749836845104) (lf 1409392645)) (node (lf 7046750245) (lf 109961766567966) (lf 7046750245) (lf 7046750245)) (node (lf 97926681079912863791333380) (lf 1071941932861472780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792233005) (lf 8707908112678497615880) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017446539126980612) (lf 783720904101576748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855780147877691534) (lf 14362001486) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028197523471) (lf 138004279394336) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986667575) (lf 738668406630514702) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801155093) (lf 7895891089861657165840) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 1135001672419491884) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510272537) (lf 891813891691561016) (lf 6510272537) (lf 6510272537)) (node (lf 3211535) (lf 6789149499130388987926) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462601) (lf 100065759117336) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 1008911876090347584) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 639585916024897544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342663) (lf 7305658340891777351716) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 963877532842246168) (lf 1108019656671526960) (lf 1105927)) (node (lf 7046897673) (lf 123156845821996) (lf 7046897673) (lf 7046897673)) (node (lf 127008023060679) (lf 1062934733740933134) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497500845) (lf 8781289767206029213708) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43433863667727) (lf 1008913530592428078) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 7084333437505344225310) (lf 1466419) (lf 1466419)) (node (lf 123158994157712) (lf 1044925283906158628) (lf 123158994157712) (lf 123158994157712)) (node (lf 1693418338862825528) (lf 1153012773601722382) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7822230218758660702340) (lf 6346391609265000529936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 8265006131814288850990) (lf 1515577) (lf 1515577)) (node (lf 12765570287955020955674) (lf 1071964473856475204) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3490079) (lf 1062939679260966944) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572064459407374) (lf 711652309242986520) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 8265105231896812109908) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 8707538817509052563464) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 8707691955289546227748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 1153030369411907652) (lf 11208351879)) (node (lf 59926672416805) (lf 12080234548) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028745) (lf 1130537656821645332) (lf 7047028745) (lf 7047028745)) (node (lf 1941737) (lf 7305649320498383061004) (lf 1941737) (lf 1941737))) (node (node (lf 783713206178758790) (lf 1135007172595253302) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593222676) (lf 7896125284738862252062) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330671253) (lf 891803996086911014) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445872513899808129212) (lf 828743699054985236) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118208171548823) (lf 7379481334988652527632) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639449) (lf 8265006135112823734324) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 1130533264412213352) (lf 6510321749) (lf 6510321749)) (node (lf 3506479) (lf 127550328537120) (lf 3506479) (lf 3506479))) (node (node (lf 53330676293649) (lf 9297942723055982067736) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575583) (lf 137997836484616) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 8707601867903835865096) (lf 16443547813) (lf 16443547813)) (node (lf 3342703) (lf 9076861023945032040484) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 9003056034351061729318) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 963853888912998424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441906360) (lf 738675560435449868) (lf 140750441906360) (lf 140750441906360)) (node (lf 1908841) (lf 8560117987306438590472) (lf 1908841) (lf 1908841))) (node (node (lf 900803497552822404) (lf 16912769148) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049810471) (lf 112163608428616) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249052438445024641036) (lf 1107970730551590934) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 134705544077493) (lf 8560181039900245147660) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 79724123619464) (lf 1135023667417153620) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772796967) (lf 9297969755648862617644) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 129752774836272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3482023) (lf 747680004065984534) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768329) (lf 8265006115321614434320) (lf 18143619768329) (lf 18143619768329)) (node (lf 516123) (lf 1008906378532208694) (lf 516123) (lf 516123)) (node (lf 6375989279) (lf 630578716770140168) (lf 6375989279) (lf 6375989279)) (node (lf 3522881) (lf 1099005860212703264) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 10939990040) (lf 140750642249776) (lf 4630683653)) (node (lf 3825524745) (lf 117658348077086) (lf 3825524745) (lf 3825524745)) (node (lf 125908377247941) (lf 738675560569667598) (lf 125908377247941) (lf 125908377247941)) (node (lf 13429788191944442740780) (lf 9076861008551869251592) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 112711552868493) (lf 864785697394393132) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664227982) (lf 123159530176596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879339913230) (lf 135250333057056) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 135805928259766) (lf 882783596853854222) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 83418980840614172431630340) (lf 94567664025616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505339063) (lf 9298167914032467279916) (lf 135802505339063) (lf 135802505339063)) (node (lf 794709) (lf 1062950677531951160) (lf 794709) (lf 794709)) (node (lf 3457297) (lf 140747555078166) (lf 3457297) (lf 3457297))) (node (node (lf 101165338640532) (lf 10201186328) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056363) (lf 9298167925027583557696) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 6789041405042750504968) (lf 1876163) (lf 1876163)) (node (lf 3490125) (lf 9076545771971115532324) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764803079) (lf 11544059948) (lf 8560172056890246201400) (lf 4764803079)) (node (lf 3154485291) (lf 105564793733166) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 1130538755930636302) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 9076473701182937939980) (lf 7449731119) (lf 7449731119))) (node (node (lf 87420906365067) (lf 954862087988478004) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308936883) (lf 7895990176750040891422) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 1071946881670430756) (lf 14295916691) (lf 14295916691)) (node (lf 2072701) (lf 140747018207246) (lf 2072701) (lf 2072701))) (node (node (lf 30238650343447) (lf 7084261372214724771856) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 8265060175009817395246) (lf 3825655861) (lf 3825655861)) (node (lf 1810587) (lf 140754334285892) (lf 1810587) (lf 1810587)) (node (lf 3309861) (lf 140748494503968) (lf 3309861) (lf 3309861))) (node (node (lf 999903581552459926) (lf 6420241640352802766872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592311) (lf 1130480481410842632) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 828737101985218568) (lf 7315693637) (lf 7315693637)) (node (lf 3490145) (lf 7305793448880598712356) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13356032135) (lf 13690830883) (lf 1153051260133146692) (lf 13356032135)) (node (lf 90671650296583557193433100) (lf 138550545711156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638012103) (lf 1130493676490096662) (lf 15638012103) (lf 15638012103)) (node (lf 1990771) (lf 747674507178983436) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854093) (lf 107215269249088) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 1008893184392675358) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364884) (lf 1062940781927301158) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 210014640521278) (lf 738671705970737172) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 100615985488019) (lf 9297942718657935556624) (lf 100615985488019) (lf 100615985488019)) (node (lf 466969) (lf 7896125296833490157620) (lf 466969) (lf 466969)) (node (lf 8389369941) (lf 1130537662458789992) (lf 8389369941) (lf 8389369941)) (node (lf 3424565) (lf 135247849455648) (lf 3424565) (lf 3424565))) (node (node (lf 1351843) (lf 7822230218754297856024) (lf 1351843) (lf 1351843)) (node (lf 864796144030826654) (lf 1130511267736879112) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047274535) (lf 6789149491433807593480) (lf 7047274535) (lf 7047274535)) (node (lf 3449251) (lf 828753594659766310) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 10939924496) (lf 1153052357631524902) (lf 1335435)) (node (lf 819750800901554310) (lf 9298113859841822457880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 614467) (lf 137998104920076) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 8560172030501967134728) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 878296495940796446) (lf 9597722763) (lf 9597722763)) (node (lf 91277957880799342247591950) (lf 123158724870216) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130305886871749) (lf 91269867290656) (lf 130305886871749) (lf 130305886871749)) (node (lf 1103514964915290292) (lf 9003056020057410568204) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12013707411) (lf 6346364587667236257808) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 8265006130714777223212) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 134150821412912) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227913) (lf 1044917583901622294) (lf 3227913) (lf 3227913))) (node (node (lf 2214797333) (lf 1008885487811280912) (lf 2214797333) (lf 2214797333)) (node (lf 1548467) (lf 9298167919530025418806) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 6789032397843495747592) (lf 14967038111) (lf 14967038111)) (node (lf 3227973) (lf 140753326932000) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 783715955561054232) (lf 140750776483888) (lf 11074084997)) (node (lf 3288637449) (lf 98967589650476) (lf 3288637449) (lf 3288637449)) (node (lf 8412634141899923931268) (lf 137998239137806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127639725) (lf 639588115048153100) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046280383705464964) (lf 918841537910636588) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 138553498501216) (lf 26941189365777) (lf 26941189365777)) (node (lf 13758963857) (lf 747687708499165220) (lf 13758963857) (lf 13758963857)) (node (lf 7986913385) (lf 1071934784021987342) (lf 7986913385) (lf 7986913385))) (node (node (lf 117110136283283) (lf 105562780467216) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418983) (lf 7084369475098456277038) (lf 135801968418983) (lf 135801968418983)) (node (lf 794649) (lf 1130538758749208632) (lf 794649) (lf 794649)) (node (lf 3277077) (lf 1153049058022850582) (lf 3277077) (lf 3277077))) (node (node (lf 253979) (lf 138548666662936) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 8265096218100487585864) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 8707502788712033533960) (lf 1892547) (lf 1892547)) (node (lf 3539279) (lf 891802890870849572) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2617434119) (lf 13087653934) (lf 9002902921859335503928) (lf 2617434119)) (node (lf 11745452171) (lf 116559910174766) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 747682760227078164) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407344877742) (lf 828739301008474124) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938927759) (lf 864791194952532022) (lf 96217938927759) (lf 96217938927759)) (node (lf 8929043885775664726162) (lf 8264952079822667284510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1130538757407031332) (lf 1744981) (lf 1744981)) (node (lf 1711436585126035516) (lf 8560181040999756775438) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 84022336846697872777953286) (lf 9297870661063897497616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655833) (lf 1008901980485697582) (lf 3825655833) (lf 3825655833)) (node (lf 1826971) (lf 1130533262130511942) (lf 1826971) (lf 1826971)) (node (lf 3424553) (lf 1062940778772611104) (lf 3424553) (lf 3424553))) (node (node (lf 35736342749209) (lf 774702704026288152) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228309039) (lf 698140414741495816) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 1062924286098145288) (lf 15906709733) (lf 15906709733)) (node (lf 3195235) (lf 8707755005684329529380) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4899086345) (lf 1335374) (lf 1153049061244076102) (lf 4899086345)) (node (lf 130303739125925) (lf 12214452278) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490495625) (lf 137998776008726) (lf 13490495625) (lf 13490495625)) (node (lf 16577880243) (lf 828739301008605196) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143082815497) (lf 1008911880586788928) (lf 18143082815497) (lf 18143082815497)) (node (lf 101716973625493) (lf 9298167906335885885470) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1130537658029604902) (lf 1761367) (lf 1761367)) (node (lf 17249050817) (lf 8707601874500905631764) (lf 17249050817) (lf 17249050817))) (node (node (lf 118208171532423) (lf 8264952072126085890064) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 1135006070466002996) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980386013) (lf 1071986464089030764) (lf 16980386013) (lf 16980386013)) (node (lf 3506487) (lf 1062950674377408544) (lf 3506487) (lf 3506487))) (node (node (lf 1351717) (lf 8264961083723387158552) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 1130531058946473992) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912794663) (lf 9002758780282980319240) (lf 6912794663) (lf 6912794663)) (node (lf 3391869) (lf 1098969576328527910) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 8707691956389057855526) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 8265006119719660945432) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 141300197744825) (lf 1130537656016338952) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577847527) (lf 1044909887320358920) (lf 16577847527) (lf 16577847527))) (node (node (lf 84122371432581) (lf 14362632278) (lf 1153055660595642472) (lf 84122371432581)) (node (lf 1062952877763674252) (lf 109964048269376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5302231115) (lf 1130512368188047382) (lf 5302231115) (lf 5302231115)) (node (lf 7852433461) (lf 1107962482066325516) (lf 7852433461) (lf 7852433461))) (node (node (lf 10035244966473436872716) (lf 963880282359513160) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 6936804533563976614036) (lf 783720898397323308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 138001057775664) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 8560117993903508357140) (lf 3187075) (lf 3187075))) (node (node (lf 7896026202252887867526) (lf 7822239221555506102288) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532897432) (lf 8265006136212335362102) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510338127) (lf 1130538762238869612) (lf 6510338127) (lf 6510338127)) (node (lf 3506491) (lf 1044942872669356064) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 878300893047848976) (lf 1062950674377408560) (lf 1089541)) (node (lf 3288653861) (lf 98966650126366) (lf 3288653861) (lf 3288653861)) (node (lf 1728707) (lf 1130531059214909452) (lf 1728707) (lf 1728707)) (node (lf 68726792478765) (lf 8707754990291166740488) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42334217674763) (lf 107212987547678) (lf 42334217674763) (lf 42334217674763)) (node (lf 131403384971431) (lf 123158993305676) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 138001057775648) (lf 130306960629957) (lf 130306960629957)) (node (lf 974935) (lf 1153055654421626892) (lf 974935) (lf 974935))) (node (node (lf 1220629) (lf 7379382255796850196496) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 8265060173910305767468) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167513) (lf 17181925424) (lf 5839167513) (lf 5839167513)) (node (lf 3260685) (lf 7305649325995941199894) (lf 3260685) (lf 3260685))) (node (node (lf 3825410057) (lf 94568200896536) (lf 3825410057) (lf 3825410057)) (node (lf 1564843) (lf 8265060184905422045248) (lf 1564843) (lf 1564843)) (node (lf 140752589668572) (lf 9002641686692668473352) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211591) (lf 140753998102560) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 918841536568459288) (lf 1099008059235991600) (lf 11074183301)) (node (lf 3825606665) (lf 11543363628) (lf 3825606665) (lf 3825606665)) (node (lf 98531217785703672605851654) (lf 1130512367651176462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980484269) (lf 7305550241306580729868) (lf 16980484269) (lf 16980484269))) (node (node (lf 25840603766799) (lf 819750800632234030) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288702993) (lf 8264916051025648255006) (lf 3288702993) (lf 3288702993)) (node (lf 15101141137) (lf 882795697320525860) (lf 15101141137) (lf 15101141137)) (node (lf 958569) (lf 1153011674090078222) (lf 958569) (lf 958569))) (node (node (lf 810731505810817156) (lf 117657408552976) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076626847213796245654) (lf 864786791201767470) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 1130531062973005892) (lf 761883) (lf 761883)) (node (lf 3408159) (lf 828752495148040224) (lf 3408159) (lf 3408159))) (node (node (lf 18144022421519) (lf 7084261376612771282968) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953559221) (lf 1135023662652096590) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 6789068426640514777096) (lf 1990851) (lf 1990851)) (node (lf 3391835) (lf 140748494602276) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 1153056756886061112) (lf 11208302727)) (node (lf 59926672416811) (lf 105565196386356) (lf 59926672416811) (lf 59926672416811)) (node (lf 7047028805) (lf 1044920335634071572) (lf 7047028805) (lf 7047028805)) (node (lf 1958121) (lf 6125057699778824273932) (lf 1958121) (lf 1958121))) (node (node (lf 783705509597364358) (lf 963877534855512118) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987297813) (lf 864777995108745246) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 1130504672680280102) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445872513900345131228) (lf 1153055654555844622) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118207768879251) (lf 6641611572038928285712) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543157) (lf 7527136372163099492404) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 1130538759688732742) (lf 1663131) (lf 1663131)) (node (lf 3506477) (lf 101158828245024) (lf 3506477) (lf 3506477))) (node (node (lf 35736342700049) (lf 7527055291976643887128) (lf 35736342700049) (lf 35736342700049)) (node (lf 516127) (lf 747682759421771784) (lf 516127) (lf 516127)) (node (lf 15906676933) (lf 6789140484234552836104) (lf 15906676933) (lf 15906676933)) (node (lf 3211631) (lf 9076843009546522525732) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 9002893904764476096550) (lf 1335429)) (node (lf 8412526040113556504708) (lf 918817892102406168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 140754333794312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 140746615554056) (lf 16577781927) (lf 16577781927))) (node (node (lf 684626317392527492) (lf 15033720928) (lf 1153056760375722092) (lf 684626317392527492)) (node (lf 26941189316623) (lf 117660629778496) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 1071941933532561430) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104664461525) (lf 7305793435686459179020) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731956877) (lf 963886881576763476) (lf 9731956877) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 7084360466799689891884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 138001997414448) (lf 135804116164759) (lf 135804116164759)) (node (lf 3260675) (lf 8560181044298291658772) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 864770298527350800) (lf 18143619768341) (lf 18143619768341)) (node (lf 499755) (lf 7896125297933001785398) (lf 499755) (lf 499755)) (node (lf 778327) (lf 140754334695542) (lf 778327) (lf 778327)) (node (lf 3408193) (lf 1098987168514752544) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 963849490866135056) (lf 891820483057057840) (lf 2483134469)) (node (lf 3825606695) (lf 112160789856286) (lf 3825606695) (lf 3825606695)) (node (lf 97926681115941660810297348) (lf 698140415144149006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429788191944845590572) (lf 9076842994153359736840) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95117487743115) (lf 878297596391964716) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 15033172046) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879339946054) (lf 129752774836256) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 135805995245751) (lf 747675606019473422) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 46732801122309) (lf 8264825971336519286800) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669491) (lf 8265096202707324796972) (lf 135802102669491) (lf 135802102669491)) (node (lf 712777) (lf 1130512370469748792) (lf 712777) (lf 712777)) (node (lf 3244303) (lf 9076545764274534137878) (lf 3244303) (lf 3244303))) (node (node (lf 101715094446217) (lf 105563317338136) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 8265096213702441074752) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 6051171642093026263048) (lf 1892581) (lf 1892581)) (node (lf 3375437) (lf 8560036937906308562980) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1006706695) (lf 10940039198) (lf 140753863868464) (lf 1006706695)) (node (lf 10920724719606016802824) (lf 138550008840236) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1035945575462789314) (lf 1071941932995690510) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127393965) (lf 9076437672385918910476) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81604190059559036492267526) (lf 1135002774548742190) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3691421747) (lf 7379481342685233922078) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1130531060825522212) (lf 5839167571) (lf 5839167571)) (node (lf 2072827) (lf 828740400520232974) (lf 2072827) (lf 2072827))) (node (node (lf 954862087049461892) (lf 6420178585559972954128) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558581) (lf 900815588220796974) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 1130537660042870852) (lf 1827037) (lf 1827037)) (node (lf 3522847) (lf 1071946878649925664) (lf 3522847) (lf 3522847))) (node (node (lf 122606218043535) (lf 7822131139562495524888) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091061) (lf 9298122900026426048596) (lf 16980091061) (lf 16980091061)) (node (lf 7852597349) (lf 738665108095631368) (lf 7852597349) (lf 7852597349)) (node (lf 3375457) (lf 9002839860469435924516) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355835527) (lf 13423108168) (lf 8707908145663846449220) (lf 13355835527)) (node (lf 33538393350157) (lf 116560312827956) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512069) (lf 140754333892628) (lf 13490512069) (lf 13490512069)) (node (lf 2105581) (lf 8560027917512914272268) (lf 2105581) (lf 2105581))) (node (node (lf 1187857) (lf 900827140743299136) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 9298077834343338311710) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 1130512369261789222) (lf 134704470204565) (lf 134704470204565)) (node (lf 9335178535360133824700) (lf 882786895388737556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100615582834823) (lf 7527055287578597376016) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543129) (lf 9298023803242437673012) (lf 4362543129) (lf 4362543129)) (node (lf 6510321741) (lf 1071984265065775208) (lf 6510321741) (lf 6510321741)) (node (lf 3522863) (lf 129749620228128) (lf 3522863) (lf 3522863))) (node (node (lf 10625612834976808763408) (lf 6715425574329711493144) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12819292335) (lf 828747552714588168) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 9002749773083725561864) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 1153052357497307172) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 1597475) (lf 9076843010646034153510) (lf 1335431)) (node (lf 100617059360903) (lf 1134990677303214104) (lf 100617059360903) (lf 100617059360903)) (node (lf 1597507) (lf 1130493675819008012) (lf 1597507) (lf 1597507)) (node (lf 860233) (lf 8707691939896383438856) (lf 860233) (lf 860233))) (node (node (lf 900803498022609030) (lf 16912449603) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 61026049777679) (lf 13422411848) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153036) (lf 140754333909014) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1135041812513980628) (lf 8707754992490189996044) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1204243) (lf 1008923977362178134) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 7379517379178834346028) (lf 31339772796951) (lf 31339772796951)) (node (lf 999917328870719638) (lf 138004547862576) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3514795) (lf 82466593570838) (lf 3514795) (lf 3514795))) (node (node (lf 2214797335) (lf 918813494055895056) (lf 2214797335) (lf 2214797335)) (node (lf 417835) (lf 8265096208204882935862) (lf 417835) (lf 417835)) (node (lf 778271) (lf 6051162634893771505672) (lf 778271) (lf 778271)) (node (lf 3547567) (lf 1108013059601661984) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 1044943972181000240) (lf 4630814725)) (node (lf 7046897703) (lf 123155906297886) (lf 7046897703) (lf 7046897703)) (node (lf 117111747289221) (lf 747682759824424974) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980484331) (lf 1153055654153191432) (lf 16980484331) (lf 16980484331))) (node (node (lf 112711552835717) (lf 900827139401121836) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 138552693194836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644899552838074382) (lf 138005219033120) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 135805928128694) (lf 891790796242812942) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10182981059645284720644) (lf 95667175669776) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107859607) (lf 6715425586424339398702) (lf 101717107859607) (lf 101717107859607)) (node (lf 696393) (lf 1071957876786708536) (lf 696393) (lf 696393)) (node (lf 3490065) (lf 8560172038198548529174) (lf 3490065) (lf 3490065))) (node (node (lf 828746454143238280) (lf 116558433779736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 918844280381472840) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876131) (lf 7231763262812585050120) (lf 1876131) (lf 1876131)) (node (lf 3359055) (lf 1153012775078117412) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1543626759) (lf 13087637548) (lf 9076680890955053170744) (lf 1543626759)) (node (lf 11745468587) (lf 109962840309806) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 698140415546802196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503516619794991923246) (lf 738667307118886924) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 96216999387275) (lf 954870335466537012) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 8264925058224903012382) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1130534359360454692) (lf 16309215443) (lf 16309215443)) (node (lf 1711436585663037532) (lf 9076626824669780443150) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 47830836387863) (lf 7822131135164449013776) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543159) (lf 9298077843139431333934) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 1044943975603830854) (lf 1827027) (lf 1827027)) (node (lf 3162407) (lf 91262686642208) (lf 3162407) (lf 3162407))) (node (node (lf 999903581552459918) (lf 6641602569237720039448) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 698136016694919176) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 882780298318970888) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 8560172045895129923620) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 13691543628) (lf 1153056757691367492) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 105565330604086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512009) (lf 747682760361295894) (lf 13490512009) (lf 13490512009)) (node (lf 7986913395) (lf 8560036924712169029644) (lf 7986913395) (lf 7986913395))) (node (node (lf 18143082831881) (lf 954868685058244672) (lf 18143082831881) (lf 18143082831881)) (node (lf 103916265447589) (lf 1134993975838097438) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098995421161226388) (lf 1130533259983028262) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 210014103650366) (lf 7231862348601457147924) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 118208171532435) (lf 7379508356586416799760) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 8265060178308352278580) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369933) (lf 1108013062084804712) (lf 8389369933) (lf 8389369933)) (node (lf 3359031) (lf 17180262432) (lf 3359031) (lf 3359031))) (node (node (lf 1368227) (lf 8264952076524132401176) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 891797947497889800) (lf 1581121) (lf 1581121)) (node (lf 7986864231) (lf 7305658325498614562824) (lf 7986864231) (lf 7986864231)) (node (lf 3187075) (lf 891803990382477350) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597579) (lf 9664225296) (lf 9076897053841562697766) (lf 1597579)) (node (lf 1035927981531652258) (lf 8265105198911463276568) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 680003) (lf 828747552983023628) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 8707745983091911983112) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 783715955963707422) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 138551887888456) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 137999849668640) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135041811574325428) (lf 1153049057351761932) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14161191059) (lf 6420151563962208682000) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 7527172396562072010796) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 138005084799024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 1098960780235374614) (lf 3326217) (lf 3326217))) (node (node (lf 1677893641) (lf 1134986279256702992) (lf 1677893641) (lf 1677893641)) (node (lf 1548459) (lf 900825483825446976) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 7231754255613330292744) (lf 1843297) (lf 1843297)) (node (lf 3260741) (lf 1108016358136594464) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 810737553325326360) (lf 1062977062656868400) (lf 13221568645)) (node (lf 7046832165) (lf 100067101294636) (lf 7046832165) (lf 7046832165)) (node (lf 8412670170696942895236) (lf 828747553117241358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307900154029) (lf 6051171644292049518604) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891648401546) (lf 94568939372588) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362477615) (lf 6420241643651337650206) (lf 4362477615) (lf 4362477615)) (node (lf 1843405) (lf 1130494776941264932) (lf 1843405) (lf 1843405)) (node (lf 974965) (lf 1107963581577822222) (lf 974965) (lf 974965))) (node (node (lf 99516071190661) (lf 109960827043856) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 819750794927980590) (lf 135801968320663) (lf 135801968320663)) (node (lf 598041) (lf 140754334187576) (lf 598041) (lf 598041)) (node (lf 3162391) (lf 9076861016248450646038) (lf 3162391) (lf 3162391))) (node (node (lf 1302683) (lf 6346391613663047041048) (lf 1302683) (lf 1302683)) (node (lf 8389140541) (lf 9298113886230101524552) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 8781289765007005958152) (lf 1892515) (lf 1892515)) (node (lf 3424599) (lf 1044925280483147812) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764917767) (lf 12080930868) (lf 1153030368606601272) (lf 4764917767)) (node (lf 15772016811) (lf 117659421818926) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 85222083657748) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960233) (lf 882782497342226444) (lf 16040960233) (lf 16040960233))) (node (node (lf 96217938911371) (lf 878307492667850806) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 9297969747952281223198) (lf 1482805) (lf 1482805)) (node (lf 7852433477) (lf 140754334023716) (lf 7852433477) (lf 7852433477)) (node (lf 14020088509751603462204) (lf 9076689875064563744782) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 84023517438318590189256710) (lf 6420241635954756255760) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 466999) (lf 8265105211006091182126) (lf 466999) (lf 466999)) (node (lf 1728715) (lf 1071965573368102982) (lf 1728715) (lf 1728715)) (node (lf 3457321) (lf 1071947978161569824) (lf 3457321) (lf 3457321))) (node (node (lf 53328528793625) (lf 8264916047727113371672) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228309023) (lf 85221278220296) (lf 4228309023) (lf 4228309023)) (node (lf 16443580645) (lf 1107960283042938888) (lf 16443580645) (lf 16443580645)) (node (lf 3309923) (lf 9002902910864219226148) (lf 3309923) (lf 3309923)))) (node (node (node (lf 79791760533807327459983364) (lf 639043) (lf 9076861042636729712710) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 116560447045686) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 828747553654112278) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224480056519836713138) (lf 891789696731316236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175837705) (lf 1008913531800387648) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025317) (lf 6641611587432091074604) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986667591) (lf 1107976778201088038) (lf 7986667591) (lf 7986667591)) (node (lf 141304224555201) (lf 828743699055116308) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 118209782210711) (lf 9297969740255699828752) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992472) (lf 8265096207105371308084) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14832804045) (lf 1099008061853302892) (lf 14832804045) (lf 14832804045)) (node (lf 3359035) (lf 1098979471933243424) (lf 3359035) (lf 3359035))) (node (node (lf 3557138469) (lf 9297978751853001097240) (lf 3557138469) (lf 3557138469)) (node (lf 11806208975238779568160) (lf 1062934733338279944) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040927463) (lf 1153012773199069192) (lf 16040927463) (lf 16040927463)) (node (lf 3416479) (lf 1107976775717486630) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 9076626837863919976486) (lf 1106053)) (node (lf 1026919682631049378) (lf 9298023787849274884120) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197728441) (lf 1107970729612066824) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 1062924286098276360) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499205) (lf 14362001475) (lf 1153056760107286632) (lf 110510650499205)) (node (lf 8707709974640019669132) (lf 112163071557696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 1044920335768289302) (lf 15772262603) (lf 15772262603)) (node (lf 139104664576213) (lf 140746883989516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035244966473436872712) (lf 963880284506996808) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 9002857885867424759972) (lf 7895990184446622285868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 107762541953072) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195139) (lf 8707691946493453205524) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551489900678) (lf 8264961079325340647440) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105565532881048) (lf 7896107283534492270646) (lf 105565532881048) (lf 105565532881048)) (node (lf 794719) (lf 140753327317100) (lf 794719) (lf 794719)) (node (lf 3522875) (lf 1098986069003108384) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 864780748316999696) (lf 1098979471933243440) (lf 872488965)) (node (lf 3825524773) (lf 100066161770526) (lf 3825524773) (lf 3825524773)) (node (lf 1613893) (lf 1062934733606715404) (lf 1613893) (lf 1613893)) (node (lf 59930564993069) (lf 9076689871766028861448) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 42334217707533) (lf 963877533244899358) (lf 42334217707533) (lf 42334217707533)) (node (lf 131404458746023) (lf 138552156323916) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 138001997414432) (lf 130305886822541) (lf 130305886822541)) (node (lf 974903) (lf 1153056753933271052) (lf 974903) (lf 974903))) (node (node (lf 29138736029715) (lf 684626313432203280) (lf 29138736029715) (lf 29138736029715)) (node (lf 93696104730989123407757334) (lf 9298077842039919706156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272585) (lf 882806692436803640) (lf 6510272585) (lf 6510272585)) (node (lf 3293453) (lf 8781388851895389683734) (lf 3293453) (lf 3293453))) (node (node (lf 84122774184073) (lf 95667712540696) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564827) (lf 954868679756595264) (lf 1564827) (lf 1564827)) (node (lf 876645) (lf 9076428662987640897544) (lf 876645) (lf 876645)) (node (lf 3227975) (lf 747687701318516772) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 954852741401444376) (lf 1108015258624950320) (lf 13221666949)) (node (lf 7046897713) (lf 116559775957036) (lf 7046897713) (lf 7046897713)) (node (lf 98531217821732469624815622) (lf 1044920335231418382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906480301) (lf 8559928838321111941132) (lf 15906480301) (lf 15906480301))) (node (node (lf 43432789811215) (lf 864786796906020910) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416605713) (lf 9297933719155262193694) (lf 35737416605713) (lf 35737416605713)) (node (lf 1646737) (lf 891802896575283236) (lf 1646737) (lf 1646737)) (node (lf 958521) (lf 747675606690611214) (lf 958521) (lf 958521))) (node (node (lf 954846693886673028) (lf 123154966773776) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 7822284274044454305838) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 1062957274601717828) (lf 778267) (lf 778267)) (node (lf 3440927) (lf 891802890870751264) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614550798358) (lf 7379409281792660979736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953559213) (lf 1008923970718318670) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 675614713043927048) (lf 1990819) (lf 1990819)) (node (lf 3473755) (lf 7305739405685070168100) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 8560181070686570725444) (lf 13355786375)) (node (lf 59926403964965) (lf 109963242962996) (lf 59926403964965) (lf 59926403964965)) (node (lf 4899512329) (lf 1130531059751780372) (lf 4899512329) (lf 4899512329)) (node (lf 2105583) (lf 738667307924226060) (lf 2105583) (lf 2105583))) (node (node (lf 783713206245908618) (lf 1008906383028650038) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025198314593337380) (lf 8265006123018195828766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 882796796832153638) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445872513900345131196) (lf 1153056754067488782) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 87421443301511) (lf 6715398548333900709904) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825639449) (lf 864790089736650804) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956932425629850) (lf 140754334302278) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359023) (lf 107756703318048) (lf 3359023) (lf 3359023))) (node (node (lf 53328528744465) (lf 783709903281045528) (lf 53328528744465) (lf 53328528744465)) (node (lf 12953575607) (lf 1130494775062216712) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 7305649318299359805448) (lf 15906676901) (lf 15906676901)) (node (lf 3244399) (lf 1153049058962374692) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 8560181054193896308774) (lf 1597573)) (node (lf 1368103) (lf 9298077831044803428376) (lf 1368103) (lf 1368103)) (node (lf 140750441922748) (lf 698136016963354636) (lf 140750441922748) (lf 140750441922748)) (node (lf 15503777959) (lf 7231952413996934955016) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 15033172035) (lf 1153056760912593012) (lf 7379382255801213173892)) (node (lf 61026184060967) (lf 123158187999296) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 1098963531296833558) (lf 1679437) (lf 1679437)) (node (lf 139104664461493) (lf 8560172032700990390284) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956873) (lf 1008922877850550356) (lf 9731956873) (lf 9731956873)) (node (lf 9002857885867424645268) (lf 7896017206044386557996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 127553751547952) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293443) (lf 9003074038853966594068) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 7822284257551779889168) (lf 13745439023113) (lf 13745439023113)) (node (lf 516147) (lf 8265060179407863906358) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 5239505895649074839560) (lf 6376054815) (lf 6376054815)) (node (lf 3473729) (lf 1107994367903711264) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 963877532305375248) (lf 1044942872669356080) (lf 4630618117)) (node (lf 3288653833) (lf 10603839518) (lf 3288653833) (lf 3288653833)) (node (lf 117111747322053) (lf 85221680873486) (lf 117111747322053) (lf 117111747322053)) (node (lf 13429720636300764741676) (lf 1153049057083326472) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552835723) (lf 810742501865848876) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071952929991475342) (lf 16912449614) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322848423038629232654) (lf 130852286480416) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 135805189939383) (lf 78068547059726) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10182981044251920580612) (lf 9297843639466133225488) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091751) (lf 9298113870836938735660) (lf 105015777091751) (lf 105015777091751)) (node (lf 712729) (lf 1044936279022436408) (lf 712729) (lf 712729)) (node (lf 3326223) (lf 1044917583901753366) (lf 3326223) (lf 3326223))) (node (node (lf 828746454143238280) (lf 109961363914776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056371) (lf 9298113881832055013440) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 6124958618387998687240) (lf 1925349) (lf 1925349)) (node (lf 3391821) (lf 8707610890496253411364) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543577607) (lf 10603749406) (lf 140753998102576) (lf 1543577607)) (node (lf 10920940896786848202760) (lf 98967723868206) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 963880284776317062) (lf 1130534357884059662) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9298226494919463764140) (lf 666609712812425228) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81605370723237347941498886) (lf 819754099167117364) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12282405043) (lf 783713201815928862) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1062939682415673380) (lf 14430150867) (lf 14430150867)) (node (lf 2056435) (lf 1044913185855242254) (lf 2056435) (lf 2056435))) (node (node (lf 954862087250813060) (lf 6641539514444890226704) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825655861) (lf 7822320302841473335342) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 1130538759554515012) (lf 1810643) (lf 1810643)) (node (lf 3277089) (lf 1098968476816801824) (lf 3277089) (lf 3277089))) (node (node (lf 855771350710796430) (lf 8264852997332330070040) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091053) (lf 9298167936022699835476) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 747672307484590088) (lf 7047258181) (lf 7047258181)) (node (lf 3408225) (lf 9076626836764408348708) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208417415) (lf 13422362691) (lf 1153049061109858372) (lf 11208417415)) (node (lf 59926672416781) (lf 117659824472116) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 137998775877654) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105577) (lf 9002749775282748817420) (lf 2105577) (lf 2105577))) (node (node (lf 9346855575561) (lf 918839888039215168) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740181) (lf 954849988058923038) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653364932) (lf 1044926383417786406) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 210014640652382) (lf 1098959680723746836) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118207768879239) (lf 7822203192758487072784) (lf 118207768879239) (lf 118207768879239)) (node (lf 532537) (lf 7822320306140008218676) (lf 532537) (lf 532537)) (node (lf 8389402717) (lf 1130534363923857512) (lf 8389402717) (lf 8389402717)) (node (lf 3375413) (lf 130849266073632) (lf 3375413) (lf 3375413))) (node (node (lf 303139) (lf 7084360455804573614104) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 1130504670667014152) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 1153011673687425032) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 9076897052742051069988) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 684626310546522128) (lf 1153049059096592422) (lf 1597575)) (node (lf 127005875364007) (lf 7896161310237346398232) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 747682759690207244) (lf 565315) (lf 565315)) (node (lf 15638257865) (lf 9076626821371245559816) (lf 15638257865) (lf 15638257865))) (node (node (lf 900803498022609028) (lf 16913031292) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 91276186993368266130636814) (lf 116561655005256) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980293) (lf 90170355646496) (lf 13758980293) (lf 13758980293)) (node (lf 1135041812513980596) (lf 9076689873965052117004) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1543675923) (lf 83572547584016) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 7896026213243641315372) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951382) (lf 130852286480432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 828744798566613014) (lf 3547567) (lf 3547567))) (node (node (lf 1677910025) (lf 9298077826646756917264) (lf 1677910025) (lf 1677910025)) (node (lf 11584834534455200006170) (lf 8265105215404137693238) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321431) (lf 6124949611188743929864) (lf 15101321431) (lf 15101321431)) (node (lf 3178821) (lf 140753058463776) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 13087473688) (lf 1062958370958917680) (lf 9463472261)) (node (lf 7046750217) (lf 138549069316126) (lf 7046750217) (lf 7046750217)) (node (lf 8412670172896167502018) (lf 1130494775464869902) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726061) (lf 1153056753664835592) (lf 15906726061) (lf 15906726061))) (node (node (lf 774698310208405636) (lf 918828887084204067) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719405) (lf 123159664394326) (lf 3288719405) (lf 3288719405)) (node (lf 15101173961) (lf 17181138976) (lf 15101173961) (lf 15101173961)) (node (lf 1112522164304265398) (lf 1044913185855111182) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516071190675) (lf 98965710602256) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669479) (lf 7822230230848925761582) (lf 135802102669479) (lf 135802102669479)) (node (lf 696345) (lf 1130534360702631992) (lf 696345) (lf 696345)) (node (lf 3178773) (lf 8560181045397803286550) (lf 3178773) (lf 3178773))) (node (node (lf 101165338640520) (lf 117657945423896) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548349) (lf 1135017065582280776) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 7305550239107557474312) (lf 1925351) (lf 1925351)) (node (lf 3408207) (lf 828752495148138532) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617368583) (lf 11678277678) (lf 1153029269094957112) (lf 2617368583)) (node (lf 11611234443) (lf 112161863598126) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 85222083526676) (lf 1646665) (lf 1646665)) (node (lf 16040943791) (lf 747674506507845644) (lf 16040943791) (lf 16040943791))) (node (node (lf 87420906365063) (lf 1135006073083625524) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308953267) (lf 7822230222052832739358) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1130537657895387172) (lf 14430134419) (lf 14430134419)) (node (lf 1711436585663037500) (lf 7305793436785970806798) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 47832447000599) (lf 7895918111459421437968) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558553) (lf 954858784151945262) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 1130531063107223622) (lf 1827019) (lf 1827019)) (node (lf 3227943) (lf 828753594659684384) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140077751713934) (lf 6715389545532692463640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 1130481580922486792) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 891787497707929608) (lf 7852564549) (lf 7852564549)) (node (lf 3539297) (lf 9002893903664964468772) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1677860873) (lf 13690830915) (lf 8707908146763358076998) (lf 1677860873)) (node (lf 90673421238059478307651596) (lf 109963377180726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 1130494776001740822) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577896691) (lf 8707610877302113878028) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 963875884313002048) (lf 26939175854089) (lf 26939175854089)) (node (lf 103916265447573) (lf 7896161313535881281566) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 1071947981182058534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720439936224313406) (lf 7305649324896429572116) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 118209782145171) (lf 810727102998806544) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 9298077846437966217268) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305045) (lf 1130538761970434152) (lf 15101305045) (lf 15101305045)) (node (lf 3408183) (lf 891813885987192864) (lf 3408183) (lf 3408183))) (node (node (lf 1400995) (lf 7084369463003828371480) (lf 1400995) (lf 1400995)) (node (lf 35737953509409) (lf 1130512367248523272) (lf 35737953509409) (lf 35737953509409)) (node (lf 7449927751) (lf 8560036922513145774088) (lf 7449927751) (lf 7449927751)) (node (lf 3219847) (lf 1044926379994775590) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335443) (lf 13087408144) (lf 1153055656166457382) (lf 1335443)) (node (lf 1035923583015338118) (lf 9298167903037351002136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1614019) (lf 891797947766325260) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 9076680864566774104072) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 878301993499017246) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 13690847308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906480325) (lf 10402267168) (lf 15906480325) (lf 15906480325)) (node (lf 2023543) (lf 8781713105571002810380) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 6641512492847125954576) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 900814488709169196) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272597) (lf 135250333057072) (lf 6510272597) (lf 6510272597)) (node (lf 3178765) (lf 1107967979624333334) (lf 3178765) (lf 3178765))) (node (node (lf 3825410069) (lf 9298113855443775946768) (lf 3825410069) (lf 3825410069)) (node (lf 1548443) (lf 7822320312737077985344) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348640) (lf 7305541231908302716936) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293509) (lf 140753461166112) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 819744752580083736) (lf 1099005860212703280) (lf 10000375941)) (node (lf 3825508361) (lf 105564659515436) (lf 3825508361) (lf 3825508361)) (node (lf 8412670172895966150788) (lf 1130504671069667342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980484325) (lf 6124958620587021942796) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828891447050372) (lf 107213927071788) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719377) (lf 7084324430306089467934) (lf 3288719377) (lf 3288719377)) (node (lf 15101173905) (lf 90170355744804) (lf 15101173905) (lf 15101173905)) (node (lf 7986913337) (lf 140747018076174) (lf 7986913337) (lf 7986913337))) (node (node (lf 117108257235077) (lf 112159850332176) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 7896026214343152943150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792315561036808216) (lf 891820488761327684) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3211543) (lf 1153056754604359702) (lf 3211543) (lf 3211543))) (node (node (lf 1269907) (lf 6420178589958019465240) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 9298167929425630068808) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 9076437670186895654920) (lf 1990891) (lf 1990891)) (node (lf 3178841) (lf 1062939679261065252) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 9076843020541638803512) (lf 4765048839)) (node (lf 1417261) (lf 123156980039726) (lf 1417261) (lf 1417261)) (node (lf 7047028807) (lf 882790749048438804) (lf 7047028807) (lf 7047028807)) (node (lf 17248936173) (lf 1044912086343483404) (lf 17248936173) (lf 17248936173))) (node (node (lf 96217938911367) (lf 900819991971561526) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 7084369466302363254814) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704818709) (lf 91269867372582) (lf 5704818709) (lf 5704818709)) (node (lf 141304224719085) (lf 1153049057485979662) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84023517546404981246148614) (lf 7084324422609508073488) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 7084369478396991160372) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 1130534361642156102) (lf 2056403) (lf 2056403)) (node (lf 3391789) (lf 1098969576328445984) (lf 3391789) (lf 3391789))) (node (node (lf 35736342749201) (lf 9297933715856727310360) (lf 35736342749201) (lf 35736342749201)) (node (lf 516151) (lf 137997836353544) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 140746615422984) (lf 15638241477) (lf 15638241477)) (node (lf 3178861) (lf 1153030367264423972) (lf 3178861) (lf 3178861)))) (node (node (node (lf 84122371432583) (lf 1597518) (lf 1153055658313941062) (lf 84122371432583)) (node (lf 846771849111306380) (lf 117659958689846) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15638012041) (lf 1130504671606538262) (lf 15638012041) (lf 15638012041)) (node (lf 2007157) (lf 1044912086343614476) (lf 2007157) (lf 2007157))) (node (node (lf 26940249612301) (lf 1135012670153392192) (lf 26940249612301) (lf 26940249612301)) (node (lf 134702591025301) (lf 6715398563727063498796) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839052823) (lf 1130538757541249062) (lf 5839052823) (lf 5839052823)) (node (lf 17248821441) (lf 140747420860436) (lf 17248821441) (lf 17248821441))) (node (node (lf 6715326495144419672198) (lf 7084369458605781860368) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532897460) (lf 9298167918430513791028) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353237) (lf 1130537662727225452) (lf 16980353237) (lf 16980353237)) (node (lf 3391803) (lf 1107986671322202144) (lf 3391803) (lf 3391803))) (node (node (lf 88255274414894044026257412) (lf 7379562404179991855128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779502624) (lf 1130533257969762312) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16577798375) (lf 828737101985349640) (lf 16577798375) (lf 16577798375)) (node (lf 3441021) (lf 140748628820006) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p31328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb4066443d883e10f28ecc0cf23461e9a8ebc3ab055547561f3833f073610228e2c47d23891cf601984df022e10b40af87970fea1cf28e9c3390309129e20f8043094d0bbe17b82ef076918be30d862ea3a3045c0af51cf8b7616f4011432b86560ed2253c4a7087514262848566a39b05c40db51cb80a646d28e4c7f70fb616aa110c1f50441471e300846f238b177c30c51c389da0bfc34d51c1866e0882899c1a9226546fe33b86df0d2946f612e83b4a37700a428d46e38dc61a5a8dcc6770d6146de30184e8a36b10642fc84fd088d46ce2df865a8a37105c2eb84dd0859146628c85550a3546c6039874ca35f133c28b51ad8cee17a42e451ab89be10b285ac41f216946a620c844702ba1d043d443478c16019c2294345868a0e8c1a351a780aa07140ae51a58bba18628d1c7ef0e594406005800702fd1136210844c8e831fa43a0430f80da1142185c30f07360c2a589c07322012c360b5859b0a2d06960d28b6d07862c320d2c3bd07720eec5894187834a06747754183830e004c0c1519f86c2467a8d0c1f3008208128cfc37306de27ba34ec11902891a6634e85b10d3120062ba80a7229a18ac13b88010ec71fb43b14baf8d061a145d7519d8bda0832273c4e70acd466e04d80b6a33319dc34b43338cee17a434b41d5873e0e642cc81d4865b0ccc19683b4a32f0fb419f51958a6626d28c9c0a715493a6e36486c71d35464604d80e4a31f026c07046b98d9a1c0235ac6b50b721ae2865c1bd2196159a8c6c3e92225462e072825701360a1a8c2c3a505011e568a391848f0f204c1cb87950f0d46261919187901a1de63f98778a30b26e48c1c1d9146927168c1918503d607844e25185a306273c0ef8a04a30707640f381e515cd4606140828904ae02e28bfc6b30d620cf428a517d86721452375c6eb03d6079c4d6517ba2f607940ef89a2a2f726b40ec8a28a2f3026c05c5177838202e28bac09b01c545ce0fb8257004545c61468968a2df0fa4204516d802a17228b5c5fb088b1064222499f8832017c223497d859e0ed24bcc1f50c1217223d1c7a312fa1a044bc47a38d061a144cf47198f461fd438c516980260064071516784aa0aaa3f8c3d507f51c4638887f0a2cb15bc36a442b882e10aa8b1c7f50f4545868b091631eb208947a45163847a08c47a051619e863dac1158f54a2bf2a1451581db135d45761e086d68cf31b3c33c4cb399661b0465446798cf2159a8adc255013a03828acc6910dd1455e08c8146a2ab12142b68492818305ac2cd81d6817b02f400480c0a2a7078408250b787de42da8a8c1bb07ba054c0e3514f83760f8406581c8a26b0f5489a468d8d1a1a1c2e4514d878618ac36d514b8b3e0ffc8a4c7d30faa1e420e9c1bd03a5451e0f381e113451bae4dc81e5151d104e2c086ea829f1b3437486eb0cee178c2e441498292002c0a7441183e600ec2f582fd0415025e20983990821025604b80070129451602384388e13135c01080130a2e145430584508e0f0014384870688ab01c422a51438b3e1bd48a0d09d0f99115621085110c16115289ec511227944fe2ef843689d307d419a822089cb13942748566a27b0cf4893513b8cee0ce435b513985ae0ed289bc6c90d86405289ac3bd07fd44ce08c8184a26311b4891512f883e07cc0248022a25b133c2b3512b84aa09fa39cc7f70e7131366278c4d0acd44a62f6804908751e7e3e5879ea24f19dc35b512588e643f630091228237046c1da40a1838202823a1d0fd0e85113e210844ea247108422851218c0e446e30782ac8e9b108488d47178e9a167c38b87d6a22f445c3a1511f8ca20ac288ec4af21671c4c3a447b9a1661ee288dc60f08a144663068220844707d4111511790121f3288ac139027e008a889c255056144462be84f0a21f108422a510da1fe167a885c4210c1e1152884c1f50c1e088a3cdc79b0e471fbc39151078792103a3dac8090f691cee3f4873a8fc31fbc3f051058cee1a52881c6cd0dd51e663fb8798a203183c11047138e261ee23afc7fd0ebd43fe3fd87cea1fb20243fc47bd8e221ef287dc3c721b943e63cc87f70f8143de0b581b6a1eb06f40e080e2a1e71a0c1e086d8a1e31dcc3f987fe900f201c404876ea1df095415650ed8b5a1aca875c6050d6543a603b8dd0a1cf42743fc50e5878e1022871c37b213543861a483ab0569437e0fb81f90769436e86d83fca1bb095414250dba12a1bd286cc6cd079e193437650d780c2024400480e2a1ab42fc1fe50d38e261ccc08250d1a17e0fea39ac791020a1c5638a8734a19f0e047b250cd81be0752865c12103a51dc63fe8770a193108c2128566a18f02d41008286a18b0b3c86050c3877a2a72860c25507960ed285fc7fb0f1942f64d781e5127942ee1088f54a17305040dc50b7837a05a40e950b58bd210f23aac7f50ea903a637990950801039e073801101d11f6640983fb0f271c5c3c9476d8e2e1db2382c7050fb216aa859c7ed101d42c637a90af853a42b640787698fda1da2855c5950de91d9e4048766a153046401150a7837a0752852c4cf09e51fee3fe87faa1471e2c850c8090e85427e408874b8faa1d2a84ec809100d426e1e28408a1330f2c140509787fe425640388090f15100e2c2859e8803100c1c48400a12706ec2c483d7038d424631083b10acd) (ReplayFast.packedGroup 6 0x205c03080a3208e024401e803b20e23fac14182691032056c4b0481988ca11649149082902f11fc396d0830e17411c123823d2449056e07f8f98825f11d483e40059e7a411c04c80f3025e115c6c081c3000a1c2c01c815b01191c2e02a904700ce019483e901909fe17ec146872d088d056e0619047010606b47cc920d039e41841fb901907e20fac8b840058386411c07980991e7a3c4408b8191005648ec02a88171032001438587412346056c0ae80cd062213fc145828d20fa442480c523ba08e03cc0618083241a073c80c83f1051a24d26c0cd811e7948e68238d851b0606b48308239048e08b47f591ffa106262c80c4d81a08e03cc7cc8991838a24c24c5c6030bc220b6110821f04164314104426d8bda082a097c095208e03cc06180a31e7a04bc7888039035a3e6483083f7038a262c4a9826d10470f1c2048315874a0a12136d04701e63cf47cc81c507ee254c4168feb01863604411826d04c60c548718204862b0f441f483e7129a254414883150f0e1bc24c5c1cf03a2476c1f5859b1316264c2938990905b03cc06180a303f609a4141882392be482c4a5412f8316411c07980991e7a01540518117005647fc0978feb050607bc134882301521c8c385412f9e7a045c01d84110122422c03384e120fa1464097841909fe20b48485237807a11ec04852358bda08228e1c117013200ac8e1523380c606ac04651c38832470c33c523180760812917c033082e045c84891e8a45b019c915c4770121477e03391dea453449483e5227807a11f404852259fd6418420886c52115432615490c88cf3017433c51e586f21022205c3e70815476602c91e505224762911c60d043d48860918022a43f07142828af089db13b421f521d87d6103a3cdc5d3013200bc13780ab0f3610aa8d3c117234d486e8628384a4330bfc277521787d2103290ac57709e124ae29d8529125504ee09d8122a42714047e15211807a177c21d520f8bfe1862906c1cf07de0fc410d520b87d6073a28dc0330a3548265ac81591679481e0328090a40717fc8dc50cda19a3f247d482311f6d476e2cc81d0a35b13b485a51a980ce113a400c067100133266638cc90acd43861f690e0a33f076c4d951838bca10ea8bfc67d0b91456637f8096a24f166485350cda19a3ef41168faca19b08d41238fa6a193182410f50918e760012404c60f08a5200630084528e7b064439e4121a19204823fec60d22fd1fde030912281a3015c06847f580ba46a23f9c19b23b51fb61e188008fd31b4484847dd883e480a3eac41f23591f4e1fa919e8f97079c8c147c98d9a45620e4c1bb039107fe0f781fe839706ec0e541c78376071a109c1f10425111e20c84468f8f0fc486647c588ca449a3c2c7d50f091ece3ea87d28f131f543d9471d8f121c72387c7cb0e1d1c9e3e587268f631fb43d8475d8fda1d72399c7ed0e651dce3f987728eb71fcc3ad47838ffa1e0a386c7fd0e191ebe3fe87ae8f8720243e1477590121dd23a7c7e90e9d1c863fb87208e071fd438145ab8fba16aa2a5c7c70a951f0e3e1854a8f0b1f242a547838f8a152a1cbc785072d1e063c083968eff1e0c1cb470d8efe0e5a002c70d00091c2e38580048e071c0c002470f8e1e00128f2c05923c90d1e2108346a39711848e5430f88420c3a8cec1f3233945ae02f916a818306f406044138d9a104a8a7c593229d451620f9144a40b0fa4872513f883e44fa091c1bf024519f6367867c843f07d410f421d83ea0872246c4230919424e0f19092841b07cc106420b83e6082a103c1f3040d08260f98208843707d410d4439883e10e221fc41f087d188636886208dd31b3437446e78d9a1b9a372c6cd0dc9114e210845285b707e416d420583e608120e8c1bd03a1075e0de81d6839f06f40e746ed8d9a1bb221dc41f087510de20f8436867b01bc19e472f8c161cba8dbc06f236d44260399108a253107c89450d98b024362901c4a1087548061c183c507090a26267851285070a0c1ce8288a3ff04940d951fd88e2448a8fdc60b2245449e0199126a3f3019c8fbc60722451d36033874c894f179425350c587da43128fac25f015147ce03287e6a3e3153c28951ef86520ed28d9c605236643aa8a1c58722854466046800901c90cf60fa833d2231470e38387a4a35707d419b860d04391f9e0fa87e6a24f105c2e791aa8cf310648e144d98c1a0cdc89341218cf2159c09084d8a21701cc88544eb823a159a273c4eb09cd10b620b842ca3db0ce435a51bf8bc646fa8e0c1f52381470e27f8446962707d419b8b12a3830cd458947ef80da443a3f5c6770bd2470a3f3c60d23811f9630686b082bf045c0c8815e8fb706b48f645098a1e14223abc45722451cbe21080710a22114a32ac6550b561f943fb87da88a315f427944498842019c22840d1851a17ec0f88419095647bc3f387eb0fde1e243d387570e5e1124109815901a147be255861b0ca91ca63fa87288c5f09bc2e984910c5d47b601c80928efb20243be83968007065400151eb8bfe18642d886b2a3d3045c0c884df006604ca8f3c3cb061947962fb84ab0889478e33b86b2a3c3123c8bc51df8842180423b845089f307d458944f589ea153c27c51dd878e09fa396c72d0f4d476e017811709be04ba001c059083213fc0e2844723521e9c001872d8fde)) (q (ReplayFast.packedGroup 6 0xefc2ca92e8a5db094c15d87eca5d7135c09152458de61a7c3529244a5d3094c3c352e780720242972c3c90dfa47fa971c3c922054b861e486fd081d4b562ca83e50d564b52206c3c506f6103296fc06b0435491654c8171068542ae1f290aa8edb427492242eb877e07f41b482ea853b0a743b684b0a5bb0fa487152db8dfa440a96cc2ff0d2d1e1e35382cd0f0e1bca96bc21507054b3e1e29250a4e728ac93984c9259d4b560ac86f7213e072a88fc0c3223d4b4e037821aa5a3179c10352cf935e077454d5273a4e626ba3c0c7790f014b361088296a1e343c417352cb8aee490a964c39505cd4b1e37d8096a58b081c2f585e70dd94b0e3599040a5830dec04b52458b0e491295fc62b0aea1b728a6c575229912562428494a57b49843c652bb842a465a95cc6410c6e172295bc3d9251f163494752b58d4a4ace1ec86f2a5630d843f8477b8ef628aa8f2c3e723c94abe84e92ad8b0e491a955c3e5251d4aa605880ad00454a4e1e79292a1a3434436c52a78ff24274952c595248d4a8e1fd92a1a17e1b6a94fc20f06414a4e2bd9292a53701ac158477b8ef62a1494d929d83be24f294dc77b09924a3294cc4d302454a5e1148ff6a52b044414252938df2457a948c7fb0db14a3e35286f2a51b2a140f18a9aa5171fe487952898b26032c0e5528184fe179c105527f878e494293cc4cf0a291dee2ca83e50ef60f1c93c91ff081e025c1f4834b06f649fc53b52798df64a043bd927906f20dec53b9287153949e654e9279078e10241f38a77250f1654923880b0ff62a6c941c56f21e6299a93cc3c708120f9c53b8a9d078e10241d1859507ca491c353880b101a1fec3bc928324f22a6c2b78a9702820c2433f86d907160d74942c21106414a0e2998a9aa50316541f2877b078e1bfc8ff8a7722b2103c1a5837b07d249fe5338a5524fb0b34353821106421de44069246a4f71a943538b86a4f3481452a5277890a12c293ac141061149c603580228ef71dec4d7515f8c8a440a3bdc18b03ba49c48af8a9b0dfe103c92883e722b216541f28a5514ee054c93b877b0e9649d293bc21106961a9c19340b38c8e02cc14252758396032c54a527383b224f2859d0b3096149c61e3915ea4df166485b477f859a08443bf8769053149061f89240a4db0f94379926ba13e0722934c60b0899499e2c8848524bd499632986f4a4c7202c930c7fb21e5497e37a87b909614976186925b87560a0292cc4272252124c0518282a4af15cc34086d8a4ab439c36c47898f122042929c785102149461f4840ea49f0fa4158524ba4961dba926c6ab0de5492e84e9246a4931644923c3df248b1a9c37952438b2e1692920c0db224d48fe06d82b08edb1db43dd523d8c16112291dc789100548e62f58206a45712342b3509b87ce0dd484d5229808a0812912c1510d3e0d0a906c5e1040d481e038844ea3ff0f9c1bc840ca2a7029c06282bb0392454c39987488e331c6422351e1924e24740658918a35b178401d8208900311dc40050a980d242a28d3c59b03a545c603691f6a1931e2c1ff50478bda411a79ec0451e7942362cd90a6a117001c1055089843e431411044e980de13a2841c0450bd60c0c105507d808610e2838c5ed009210fa830c3e721c5411e024843ca03311b43ee4feb8bbe11e43ee4f99808e46b23eec0430fb93cf62f08f1185f6082a770c07121f936063008d808c43121c3104ea1859e0d0a719c60108de46926c2c5e10c313606239830e82b7183c10f4003800638cc823824902b520662f5820a819b0b3c1f683428007000c23a80cc902f13bc394c54d0a2d03360018067019a3fac01d872904161cb62d691228e53411c00180670e52420c0668feb00761cb4049474f87964372396c2470462418480c837709f11ca68ef80028e4b050485241ed82ca048a001c0030e5900160b191728007205c83e80cd1fd60014001845920e2130489440039b0636140668feb03da406401d8817208e000c770806101261c9411690608e4b205c83e81ab1e7a146427f8a98800741f46c18d85019a3fac0f690190bf600ec40b800501da411c1468f99000608b479e90610e17018c0d5809283db00ec032898a825f178410440cd800a043c82380cd025e3cf2066cee1000a03b482381111d423e640ca802d838a0264134802d00aa02a438f87250e521d3c06682bd03d9001638580048e9b137c216470b80c6411c6c28d83025e3fac01d923320c2091c11691fe825f08f41128239210640648db9060800b00147508037025e41f4033870b2456420a385d047103204bc83e8475025e1d3483e412f9e7a04bc77080051d4200dc3858d81240e40626c0c4ff00aa00dc82385fb0462420c6c087a90e8208b48308095031606b47cc91a71e21360627f844708b241c42ef87dc8e17411c23f90830e16206611890188e17115c79e84ff1dc2015423f90830be2111c3d2879900ca11ec83887c51e2248e4046412f800a3a8401b8f3d208e0184048808d08ae04bc80c805b08ea41f427f85fb088e1e943cc822d20c206b478882250e163fac841841108fa422c28d9070825f01840028ea1006e02440978061219242240028ea1006e024422b8f3d1b0a360c02e84ff0bee111c3d287990e16420c23e898b20e23fac2ec803523c210aa0add0830cde4232002c0051dc2) (ReplayFast.packedGroup 6 0x19ce12486731a8601243cfc23b199519ce07e845d0ce51e6e3cd82491aa91e6e13785650aa6181c891846d095222b445f47058cca17da339c4910f3517de44d800d001e0e7c1d882850aca156c1d38553075a15843f488b9055a352c11d8249048a1c142fb8cd31ada19cc69a4705875a15846098c23183a19ce2f086030fce33622fbc5530aca226c2ad85610fd20ec41d388b9055a352c11d8249048a354425482b1004a0034007839f050a09bc2fb8673262212446c08d3e8ce722b46a145f78bee350c2e9862f09221174215c7e30f3e10aa2fbc5f7083209bc30d86031646330c69385e10ba618bc24885c90fbe22dc33987049647180c1d68561236e1f9c59185e119b3172497d867c9647156c22085610a3a33146388cd9092214145914d51801a003c1d685610092332c6bd8cc29a970ec41d388b9055a154c2ad85650ac21fa444d800d001e0eb46a58d51084e30ac11e823917f22fb46bdc6030bbe1f9c2e4867d08f246926a8cd4b17a209bc1cf83b1050a15942a984a9115a2fc26a5c3b1074e22e4158810f038206f41d883a71172038c1584c2b9856012401e8be098572fc401d8cc496070cd488048b991722c0c6158be12616092410f8603199530ae58188b9261608ec11e821f0c062fe260bc04f031e4742581c39f07620a1445c8c1725fe2c0c5908c0f052228e2590c1c1037a4c02581c5530aca226c01e84a9073e0ec414288b9182e4bfc01e8b0316423312581c03d047a089458184911a8635446734c1799a608f41128d7a91730e7c1d882850aca06fc2a981c1225e12a460b8d4b117230aa988c26f148535ee67b8d6d1aa3180c10f4c178aa615940e081bf225e12a444d803b073e0ec41428d5117a208bc60b821f0c0609246114d5184de3544590c49116072c0c3298b209aa32fc41178ce7043e180c45fc2491a8522e613788ad8922290a44dc39f07620a1462088bf073e0ec414281bf074e070445c8d5111360ab40fa802325fe215244dd2ff037e0704456889b1af60a3c67981f5004616ec10f489b915a07040de80eb037e070498881f50046107c44d52ffa6264bfc6134d51917222fc1cf83b1050a15940df83a70aa60704254841f004607d4156930d262222b49898d51184d4c4e134826f199d4c469888291051a33da988c5650ab6154c2b08c35051e3132986c1c1037a03aa45cc8bf073e0ec41428565037e0e9c2a981c1037a344c60c8d17197e22e413884a9083e008c0fa82ad19be22b414a80eb187122fe1cf83b1050a15940df8553038222fc6898c19261a32fc45c84a9083e008c0fa8cdf0456199468748b9997e09c40df81c111721244683841f004607d42da8cdf087611ec987c22917d14c3660c8d130aca06fc2a981c103e644bc01184a91a0e124443c4d51982e303c609828d04d622b2620c1bf0382310245fcd51073e0ec414281bf038222fc135826f1826310610481f30b66008a45fc39f07620a1498648bb87ae0ff245cc1bf038222e445d8022913706f445f88bb1136032c6208491181d4c360df81c110a62154011530ba616089411d8be4a61732ec1178be0a6134c2411e823119754c26665822519dd4c1e08790f49aa306fc0e08c271aa2008c0f98ccf04d20e7c1d8828510a535461cf83b1050a35446799307044a333a983c5b304114c0608780e09aa306fc0e081f5004616cc6a88c2726020824667530184d221526a8c5530aca107c254930104d622ec6a893058cca08f46114d5189223542981c6651a85354620f86671aa14c062d9930104de2152980c209182522b60df81c1115a22ac01152ff84d6304a97ec4c721e91f262bf83cd0f9142be0f590aea5f70bf410352f9884a108428a52f78ade435436d52f583ee07d415552f383d2245a0bdc17502f6008a977c4cf09e118fe12d82b08c6b18fc31a85c8a5d31a2434785c8a5b70b1403b8108a507094c0649282a57f0fbc2cd817d03a54aae2dc85ad0d354a761f78169039d4a362cd816b03a14a1e2cd816b03a54a0e15d83e30ca642c2939c3ef02f2073a922c643095142be0f08a288ef714e42968a1c8c3f187c246476d8eda28ac3bd928c9fc30eec15c90ae856737ac7f082371f5d0abe15983a5055d42be1298276977f163c955496182de06da3bdc76d0ef628aa3bfd0950de51dee264929d15091db6515877b24e61db43bf83b707920f144b0834b06f22a745338683097a290453b8a9303fa0b3487892be93031a0c3428bbc92c328ac3bd896124e525d681392391f6d1dfe939877f06f61dec5158961a2b21db23bfc77b145649cc3b684c90ef628ac939876d03761bfc92891ff07ca295454a865312c229045338a7704a60aec3bf496192c225d44c08253056e1dfe1df877e971315ec96d4b718ca642bc37b476da5d21db41cd8399078a2a749438a7706f22a6c2c492830ff242741f292448edb4ba452091e5177e025c207834b06f60f441f4876d17122d445b8859524f91db63b68a66977f47945df835d14ed2efe8f28bbf07d2101453b91e50d4e295415b821120523fcc925c60d04392efe8f2840921c60d2c53383bf0eda2efc5c486830b2a0b340fe924b05cd1db653b92ef077e0f74166876d03fa0b9a3b6c76d0edd4bc62b790f2a5df1a0c54e52e994820f248f281bb0df6025c928840f06f60f445338a5514ee))) (q (q (ReplayFast.packedGroup 6 0x2f4466f824919dd2f4611782371a1d1f7e2ca92a5213e4542097c087000e0ec41cf8bd117aa01ac5ec87df050a04bc5f447df8fbe2f660438bd117aa2fa45fc806b04622f92099d091026504be097930a97a3021c5e8806f17b6030c2f181bd022626445ee4bd181862fa41d883a717ca0aac14685e3022624d24abc1c509fe255a590c4ab16b1178e2f180871642306407d80f117d2018461c4b21820203fc07c8bd100c2303a2f1c087193e304407980fd185e01845ee4087804a178c0548086960b19b420745e58eda07be2f2846503dd179669f845f1a8507be22c8d54832f16cc2da80228153179401e847b03dd021e05481971642178c5f6803b160a02a40cb823d18262f6464b839f0762178c01d827f032e06f407f876d010e2fd25ecc46517b12fd60cb8025073e0e9c499866d0586103c49d4bed8152178c0cb81bf0382008c2d98bed011a207c1648c0310d52fb65828197038206fc01185b3084202a42f184c7046208f41238127037a024c5fa876d180e082c605845b19ce2fb46934c0b99d62fb46954c07847a2f6422d8cc69807049c1cf83a721c64794105822126112fd60938c971936328c1058bed86ee0882582c5e317da22dc5824bed8152065c590c1f303ea4c22582c0250cc202a42f18197004a2fb459080a91ada065c1d883a70562311c1488b0496434c1c2f14b05815235b461185e3032e0ec41cf8b2102b6087c6238d55024e12ac01d827f199609a45824bed9ada350c1d881bf074e154c2b081c119de0ab41479309045a179c01d820b1a5e008c20882fb1ae213dc63284e311912f666a1823d19892c8e01d8c40963b022c30c48bf992e08e465148b7837e070420f803d0045226e0f9803b004521269078516908f05c40da47df8cd2302a2f1c5e3032e02a45fc889b108e1f7c21081bf038207d401180450f3d211e0cb85e301522fe444d83b110920e9c45b8847056208bc0ad8cee916f31942a9856108da13c40cb8c2308da350c26f80fd098e250a44dc5e301522fe40cb8849076206fc1d381c11aaa22dc158889b225e1e7a44dcd5517f2350c22e92fd113522e61228d2e913706f444d48b78bc602a45fc88491ada065c61181c1037a11843a980eb188d226e3b68ca890931984012484787620e9c0e081bd01d6446c18747e9898e1db23a9c09901e612ac8ec45e3832e06fc0e085e30ea62fc489787e3847a2f8234ec0470d391d4e12481968bc7065c01284270d921b1436082490aa615845f68c031816301c2f191bf0cee1b7c96c84f08e3318744bc41978152343c0cb86c91a05065e0548d0f183200940df81c1032e1d4c3f487e31a3e1c6463c889b109247cc66f88470046108444484ff1a15212601280a91a1e1d4c3f481bd193e1db40df81c1109222b620f84210901226e60c80a91a1e065c01287530fd21f8c68f8719037e156c0e092f91093008c0548d0f03ea337c423c1f30fd708ac65f4719831606fc0de81ab06722fa464f8189004e03ec27d85111a1617c4029871900f91f8e3608d0e8ea702a468787e319be1f9c3a941978152343c0df81bd032e05fc19c8752832f31e40cb87eb037e154c2b081c11a0e1fdc62e84f109be0644424884700451fde0df85530ac2051c90c81448fd731e40548d0f032e06fc0e0841f00461b0468f8833032231743f586c51a351fa622b84651a0e17940f741978152343c0cb8cdf0fc708ac11b8cbf00762fa23a9c6c11a3d065e0cb8d0b0c1e156c2b087e70e4f145c8874723848632fa38fc3370d65065e63c8d0f0ab6158422085f108be13fc33c85150f4a1e6438f8be9032e26da38fc03d0072341c3e28c5c8ce7080413f45f780a601440278d0b19be470463c42e58496090c6818f11197d07be24f843a831b4714093c1bf0382473a054c66b004b0ec41cf8285113600946898c190152341c01e8be9009232fc138855b0ac2090c11f82291a1e340c66f87e7236e347c28b8c790a022922054c0251832344c44d85650aa615842138491095202a41388cbf008a317427884df154102a62a98565084e12a40128c191a2612441cf83b1050a290a012c89b073e0ec414282e5184e17dc6a3867317fa00ec97f8723031a356401d8ccf0bb207bc01c8c69082e009404c80f300b224cc05480850e3e1c9c4d287030ea6049c0ff479b837a1c12391c2e50ce62ff4391847523ed1c8e172889b0ce62ff401d8723199d06369838c4a805b03fc0c6802c8e470ec41d38225047a33cc6b48603043e11dc3fb82b08e0b1db4656467385ca19cc1248d688ce719bc6c345f7809200f4667823b17f90b9644d839f07620a142fb867305ca154c01e856509521c1413788ad007a30ac11e930285cb226c2fb86730e0a0b942488c2b0cca1fa2172c6730bee226c1cf83b1050a1c143f191f717ea09bc01281c1037a22dc6158bf1008e2f6417287510e4602ac5ea879b01c502ae04c80f3015522de2b28553084e11642548b1c8fc7226c2fb86730e0a15942a988b7084e124425487e2916f30ac5f884790fd308f45fc47e3913617dc339839f07620a14988870485cb17540fd826f03fe4c2c11e82e50c122fe48d28c028f3707ec089930d05524c2a382cbd100764c1460946738ce617dc1248665184519ce2fb889b073e0ec414287050f3619cc1248c47261a0aa43efc22f19dd) (ReplayFast.packedGroup 6 0x337c9878cbe831b06740c68bf88bcb18543b6419d833a33bc1148cca833b08dc1218cba831b2f941158be0830305c40d94081834e0232025c7a100960ec41d381bd0302179403080650556020403f818d18fa340c61e8ce301f20714146894c831b1794040807f00960eb41d3818100ca0cfc03080070f420e7c204879b0fea06f40e2819d031a178a0cec95306aa2542040c5e500ce019403087a1074e012c1cf84090cc23044335819d010217cc2558cf7046a35b2040cd2f0102340a3facc35045a30e2382c5e704fa08222f2c087006e2c8c0df81c10bca008c0fa870508fe31022f2c0870f420e9c025839f0812065c088881e8acb21ac0f18890832f06f42b241818f4206fc0e08063010e00dc59181970e0a07d419e88b7004610840c085e5031906062108063037e156c2b081bd0a2606022f2c1bd011617920cbc063010e00dc0cb812708fe18623d0c7a1193601940258c9f010e2c8c45f47a18096328c1168c9e8f3731d41168c788be733ac1168d0a8103091c1188ce28097156c2b081bd009606ac601808103ea1f9c45b85170cd617cc40481ef0eda32ca2f9c1f50fce06fc0e081bd01160224093802304420de4659881f0acb21440ef886a831b128c8bb4081809606ac2ad8561010206342ed8477109220020c6cc030102108444d87048103300c9838c0300961594040808b011207043fb80868103176c0d5855b0ac214541d883a7075a06f490783490be602140c6865d055602045ab8c9b19d62ff467345f3983e02422b2cc03009606ac0d6818b17b230ac22b80a90aca2c8c04345658aca156c2a985610f3631c46198ccb1992316465d8117038a13fc2f987f48f3715842a984f10ab614545f6879b19de31d46758c5b0be2045c0e284ff0fe91e6e0de89910f3608ac3d08c8709be071427f8af698572f640de876d015207ba601c04b035606f4041806100ca019c6158bd918061db2615c55b0ac214541d883a7075a06f42ed865d241e0ad41a4808116ae326c67e8c3519d633dc5c8c4ab243d2d5e5ab8c431ac6357414a831f0a022cfa5abc55b0aca154c2b081bd16ae36246578c4d063e14140e28ae096af06f45908c5109fe0c7c59f865317212c8614a84ab24122b3a040c55b07620e9c15a85610a2a30b463a8c83191a324c27e82951641012e1d883a70aa615840258c2b00c201940338063055631d463c8c2d190608c4112828d190e31c432e91ad1e7a1044646808118aa323c27b84ab1902138c5ab4c2b810e00dc088808c964709f4591404b8096309e0038c1f806e021a60ed17b122d065e0df81c1032d2fb6623822b18691fde8bb8647016d1fae2828b588e0b4c2468787eb19bd06765f68c38810311f43239210809702a40ce8111010e020403280670e0a179c10582fb00951c1633581bd17b24c243b68d0f19be1e8422d899080970674088808700ce0194040810f0152179c1058087009605442ad85610a2a1c140f882dd0fee310c69f8c61183e026491747f7837a1fdc62f8c5717fb11643b647f789fe06444db419d815205442ad85530ac20254046845708fe11d4025806100ca14543fb84f10e0a2ff42f3820904fa30746a18c65033a355260ec1f10be608c461c8c191a16470c62e4bfd8ac2154c278855b02a214543cd87a1033a26466aa822b198d1e86662822b1a851e6e632822b18b11c162b0855309e2156c0a8851519d6339c62d819d89fe137c0c88a16804b1c140ce8bfd08ea356423f8d690be2115c0df81bd004a1e5c8b186790d82322c6c186c900c634cc19c81ab02fd0096382819d17fa11fc6b48c271a8e009466785d9006a115c0df842d0e9a136c6348039028e06b43cd419d804a333c11d8d12804b06740038041004906760ce9083132235a40ce8c270ac2154c27885e1073e082c17e8d330d86360c33b86950cde440a0cec705132235a423f8bfd08e635640298c271a8e00a422b81c11afa46ec3d0871d183a31a40ce807d01da12e405c85e2983b35f479e86c71a6526464c88c1d17fa10443cd4c278e0a11ec5fe84791ad230761248d1293231b146be479b8d9234ca382cc1d0f361c14625806d00c230aa382c79b183a1c14645806300e230aa382c0c3198633cc3828d47183a001c1d8839f074e06f468d8bfd184e26440888d1305560a14656828d246a071497f8abc932306f44c88cac984f1c146a380ed1a0e309c0788cac9a37330c679822f1a25330e3cd8c1d00e60194615cd5908c22ff2382c1bd0e0a30ac2338bfc9857307403384591ab130760128cc31ad20ec40df839f038206f4615811117fa32b43b684691a8e44bc02184a1183930ae6618d69037a341c6a38c2b006e2ff423487049857330c6b48d1b1ab210840df81c11856008c67981f30456333a68dccc31ad206f468d87049a0f010c6834d1b88c6116c5fe8d47006e341e250917699b30ec41cf81c1017202f4020828099a711742224cc399862ff48928d59037a021c7f58d4708ba1c12661c02518830444617c037012130ae0df81c103ea01cc0114c1d850202fa44dc1bf0382226a609c2fb09e530460de8a89233e28ba607c5950391302e85183fc980f343c2318d0a980702a403381ee97eb219c41981e91119056e039815a8ec71d8c3c74bed988e08c461a4bdb993e09246544bd9993e32a41188c9a97a3)) (q (ReplayFast.packedGroup 6 0x1d961e5840916960f2c20488fd01da0afc62e8ca11eca327c7aa8b8504660b3c19f8dd100c636b40b18764a39f1834035821ea38701dc1ad8dd2a3774404031808c9a6b163c1f2879b02b234d28d1d1a3047e08cc7a051a39b9e089c6e65119839e018488c4dad8796018c6d6808ca197194c2c890cb215a1bda6d6c2011b59467e3bc8324a33b03b48628ce70382012c2f180230c4602d466c476587960ed43b2813d22e5450612a82ab21de030c3289141181d45fe0328220a2db2fb432b865922da2f628bbc21b25be01bc0e7516d8d9e31e28a9c0110171450684f90aaa25f0fd4848511fa20248ca5f6c64117d9432e32990caa237054c19151098b2a4542869d24b2212086c0378518a197032414f5091859235527f0c72b156d3b260ab86ab064936b601c83049b130ef436c4d878e023e026c1c6b9197135f612a83cd0c8a1bb46bdc2fd050135d634f879e8de30eec525463394962c8c55646318592358c1bb836f07b210043c5909d15021a9c37985911559169e31985a70c610a4e14986f09ae305ac0d94d6d86ee06026b4c5fd0b911d8e3b18fe09ac70dbc7b24bc997921e2c8508c388827190c2094d5d8c8e0a026acc59124c935563808f749aa3010c2784d4b80c201a40d84d4787ae30e260ccc19102504d68d88518826313e428c4001826a00040984d35a13e071a699c79f244a071a697d0470a9e15742544d2b87e20302693c1f918f9347e855911f181d346e06182b09a2f328464f90c49a2718541274d0f8da209641da4d0b86360a5a62bc59518ad341e03080909a07031452f476587960ed4182820122e51c5686987488a93041438a87648a0f33dc22185490a0d33f60b0929899ef110c2574cf381ce3aba667c7750ece08441aa8cce99df06e40d9806301210a4e1ca8293064133ae1f081c899cf06fc16890c0991b037c6464ce3840204f41854c1fa29a48ec60f4cdf9d9a4b7c7f94cd3818e2eaa667d285072a0a5a665c359150133261088a5e998f08048bc4cc58cfe1b62661d0a70136311a65fc3b51977429c04e8c4699032fb46404cb3946a30e45564caf86e20d644fd4cada1460ffa649c30b116e13d260fc5750c56307a647c21106aa3fca646c0dd0045322e09b80228cfb074c865818485a70b4c33e4c8796320d5c4ee4c838aea2a92640c255079643bc158874f050207d404d806b19b2080441690c10b7631f6168802298f30f2c86090df05a61722619c141186531d638a879098d30ab462f82b098cb0f5c1e98ae298c32e4c0648b4098b70f5462d4c5f80d608823f6c2c70fd9317610882bf1ea9316e1e98b4098b30b4c1da4c57818a072262ac1f305fa080c8bf4c2d879630b2628ceaf16b731445ad80c715a9314606280c915e5313660591509897095c0724c4783a6429c03480e4988737447aa8c3d80ca086a61cc0c70b26072261ac201050530ce21784f4985b0a04615c2ed0769308e1609134820f03240834c1f814e125213bc62b04ed30663c983fc8fdb0ef48a687ed100a0e443c983fe98230fbc1da4c0782a206ca601c37107f92ff612a909884ef029c13b4bed8796080c5f0c25505012f6632b86590b912e261f0915296af0ef497b455b83b2156a3bdc53d0ef52c8e2c8928295ef07ac97949918b0249123a6c59524d900ce019874c8f3f16543cf479b87be1e6a2fbc0670bed22fe2f592fa91730fac89347c7837a1f1a106c5e7041913b62f484ec916f012491a489b87922e22424c47d2421202603988088fef01248ce47eb87ca428484e87ea8feb0fac94347eb8b2a1e7c0e3869f02a2145a3f1c56d0b3d1eae96482728f4f16642d247a1a252129c13f479f87ca1bca3cdc58d24991cae2c683d90d4a1dfc1b8840082670264015813282ab163c0aa81c68e471bec883471da2821bca38dc16907de0cfa383d0a70ed91c1615682b1013649c2252c3cb24b60c1a24dc3bd24ad0e5e323828486271934209427d87a60ae412983f9072e0c4c14b420d808209f41064327893612942b34325864e0e3c19245f788ea3102276c04709d904660318119034e06122f9c5f30bee092411b8ec68bef3b3c1178ec88be736bc6d882311b7116a66d782251b59158615f8ec31d8e08a46d8418f837e07040c7455b83ba251a0cbc197103d127e32380b888db0a3c42b4445838206f4154806b01c10eb600b916c85cb078c4d1418f83e6010401140cf800e43d2055c46d00fb127c894404b804a009e335804b17a201f4382808700e619ac025807d0e0a021c3cd8bd100d601bc1d8855b074e158405582491aaa321c62380cf004e17cc1588d6d0a3a35d414887ea819f355425586611ad902ae335804b17a201f4382808700d601bc6858c3905ca12ac3308d1680fb01f43918d0e80fb09243cf404b8cd6012c0978be917f21c143f140278c3a19ac1d6856117a218243cd84e905ca092411d8d55188e321c665841900a603dc2f38705010e308c00b8007004e02644bc820b04120bec17e825f18ca19f40c7811723560a2c067872b23461c8438387a70e3602ac2d48cd300fa123c6a1845722510b96335879b180e31e46858d0f0bee090c2f88cbf088a179c38287ab010e178c60c871d000e009c03e82e5031e31723cdc79b04960924681479b9172343a382c0410e0917ce1d883a723564a6c3f3419da616) (ReplayFast.packedGroup 6 0x44061e680050826432c73150e9800a292a865d1931495430654087df14693c6e76a8037002202da5e5c53717951d8e3b18de09e2f19dc8768694965b1a4429b8b2c990f321c58d4de187760ffa699c59507ca428484e8d329b9b0c142f58308853b0f8c06486530b22121414e4c11859e30425b8c59116e136b640886f69a2f1a9c679c0c50e99328e1f28c389903160432186ec98ab20443a581548c67297c00286328eeb0f641ff429387b642743ba82930ef92f7e129827296b7018404649e98b36075a4bcd0bf07fd1f862cd817d03ad1d4630586b28d1f0fac871468984823fda316d1cf0685186e6f98de1048237da2eac54d09e1169e2af855109e113a60648104839b14dc5594031a57e2ada002c0311b5a001427481cd0d9a169c311804b2435169e01882551b5a001427481cd17be0fb41c24031839a191401841ff9daa00dc8a940319b5a07341e580310dda15fc5598537137100c62748c51000a3db40e686d30796097c16e80ed05fe1a2434782fd1dd23d0c01885d503fe1d443f08f6d1e86175414082590506097c2d3862d091e186c8c08f6f001e00dc4bc8dd104523d5247ec8fd1f7a4a5c70248fd96b608dc1218fa691f748cc76a8065069119ce2c8925e800b073436680ed000a27a447d867311fa431468b8ca3048a2f7247ec0ed000a27a447d867309d2373450291c3170919ce12a867300c2019415548fb93d2001427481cd0d9a18c447e88fb18aa13a431888fb11fa073400286cd13d203b467990d90c8a32043a78cd922d933ce2748cf3039927a600283a307e20fb46d689e91b9b32bc6e3c2c91ec927a627480ed140a2e144f48ae69b5b13a46bdc631151d33ce5c2868906ba1a9c7b28f7f0d6617fc3068f7919a708c47ab4c55859e46740b6c16d257500162748c5118aa358c00242f387560bcc1404c5589d231447b28c5518bb0dbc1b98a0498ab13a46288f6518aa0fbc076863116962b9c0628cf298ab31543188cae98ab31445a58b8523a23172628c2c9057e2d2a5efc6cd079630b4140855305fa1bb2176ce0d1ffe08a47e2427b87960bb413d4b5b9bc608ac6f844e989d21c8c0e644e989d207341d284050c8a0f2c6bd86e693f70d741b989fa89d34b1c0e6d12f039a13a41f483f115ce0fb45c286a719a61d324f4c07702a60d6c78b8dad1ba518461228249045e400a2b0c6531d7513a62b081cd07ce0fac274837b13d20afc30892df18a118460e683e707d613a41bd89e90c22432a4f4c9e916811846274837b039a0fac1f38405074a03b433980610c2231744f4cad50fbe27a2308cb4115c60afc0628ed289d307341f384e907d630f45ad44e9839a0f9c540809706ba3d5c7b282310cde3de20e6d12f039a2a3a10cce2f047a37ba0e6c4e90c220dd41bd8c55039a09540768dcd0c120864301918d0ce6030c6e3807717ba2f7a6e3cdc7139d37361e581cd0c22103c1ba8c5503ea09541108c69002e01948b6866317b72f6c5ee44e9839a315430881bd06ea0dec12a80ed09d20864301867317be01dc4dc4bdf9ba22f7c6ec90c1047a0bb46e6467387963b5433944e989d2317c0e74f138d4a2e5a6e3c3e5181e1d2c40892a5150132fe1f2914098c337f470682311c5d19ce339808c98ab073487783cb1887199c2074611a40a073210fc2cf067d0736897821f039a18445a582bf1aa91846107837b06ea30f410d92df00de45dc62a82bf18863abc0628077139d07360e68561a25e2a3a13dc27b0769073610f81cd0ac20f2c207837506f618446308b4113d22b540a98f151e2608c43378f1a98c30afc86580611d5e031462e8ae28c23103c0318cbe8ac30f2c207837506f618442b088cb01da3b548658c55968227a456a807702a6371a2b0c3cb06f60dd420780ed04021582308c40f01da44042b0c08d197d073610f837506f60734474859b0d6a31542b082ed0c213156076911921962d044f48b5d00ee055c6e3456180c601a42b08b4113d22d7403b86a91bb9158662e8c610ac1232e33682828c2323a41e581bd1a1e0dd42cd86b50aaa232c207837b01da31543089119197f32fc865cc5d057e43a44fd461180e219bc3338610893f127c13f48e983a601a485341cd879603b40e688e9039e432c625827e91d3297c0e6821f06ea0dec47482bf1975456e84e879a99773d546e882291e8523a61e580ed011a3b54005827f030a166c65d41cd91d206f410f837511960f2c207837b01da080417d808d197e456c1da9173039a048c2aa81d2839b0f2c10f840f01da0dec100808d197e07343339191857e463e7aa8eaf052a3dba65fc9e900ee373c6e882310cde37620e6c1cd01da23a40de83cb081e32fc8adcca1193a0a3c3338cb091d3087c1ba83cb06f603b41d582d105da09fc47490cba322073a474c0ed030a166c66148cb919631744744ed5806e02323a1c3e321951b563a186d497df337c5f7824717f5337e5f58d05049634425adc20f043a492c96f860319be2d041ae86a716b63b5266fc2bf16b6337a6d8c695060d337e6d88cdf04963b3a3b2d15b231e0a1210fd12f000b1d941e58409169623f407682bf19423d9464f91d1059e0ed400283430c1a087c03592731d5e031457340059eca4744167806f043e180c7b5824104963d0c6e88201000a36b28e8c20f043a310c301824b1ed5)))) (q (q (q (ReplayFast.packedGroup 6 0x2576164895ca6a316e42d686949b6307cc0fc8db0939b14ec29989cca69f01a403081b4a69b14cc57c4979877a25e46c4495392a60b249a64953929a0af44a9534d857e2b2a6d8c5c70b6a36c286ac49b077a43529a5d34b157a0b044a5534b85720b1c4a653498b120f5c89ac59f222e072255fcabf058a254a56fc35d15bd2b1e1ea91351bc22b1a5cfc5390a662e7a942c3db25092f0e2b7856d0ad62f0a4aec2bd058625729a3c3591241257e15f82b712bd347e84e90a104aa0fb468f53458026001c0a641598b1e05640e5534387b21f6494753418b8a16cc34d524d83b6493214cc2b704a60a6293ec34f24f94cfe26787eaa61f0ed419482aa8e8f0f743a34bcf8bd61a5a5becb7d179e2dfa5bec68316f9038698580e10b912816502930f16d54cf672c8dd101de3aba99dc03722f144660049118a67306ac0e953378012001c07153358416004c2d882daa66700ec04640e1875a007407053319ce6366411b8e7ea62316440649310a65f15fc881532d843630f403781aea65706ec51a5329a1d2202a993c0c32539151e2a3928aa15b2a3c0ef8a348f371f643cd429ba15a0a6a992c379012d4c8e0b78061036d4c861a783e324f94c7e11b8ffe98af0f8c62b531d8b3646ba14fc3ed053d2bee91c92d123421fdc9148afa96fb1a045be4f539ea64c6e91c92d10dcd4c6614a8ffea61f0fd498742e987720ba298bc3bd0db5151e1e08293a13a0a4c2a39246a62b478c33b8d7aa2134c5488447478e8e1de488d53158e8e1de4353911aa62715d4879511b859a0d4488d53118ca649da36ec3c10db931561f28c55251d0c4e1e78312a61f28141b889f4a33b006c00a919ca61b0f3c1da530b8036005407053078032004c07253058a824982981c351064513de26886b6893b15f42b3849d09ed2f3e3428bcea6030f3c3268b2d21b14bfe3228b2d0dcd4bf684a92a4a49b0f9492652fb859a0b9a86dc3d921b54bde94386b4a5eb3dd475f80f71bbd4bce00c800b01714b66850909d1a3d4b261dc927085270b3414952bb85823dd294fc12b15654a6e01b80b882af055c91a529787d64a0e1e3840e85271a9c149527187b2492a936c78b213a4a3a128c6a704a11cd639a8400943f107c2118a1f132128161b2836b140909461ef8353059a06ec2ca879f0e9a1e1c40680c304a21de494f82aaa4d718042e4526587360d0a3f0c3ef0fc1497e33b92ab0d65496e1f58722a4970d941fe523b873a10228eac16923a948d61ef86ab23121e6a316d29d02d218b438d5225842a0aaa90fc2d507694866140804123b31784105429fa142427469983ab1a3d0a6e14f83910535447e873928ea203178414150e98ee20b9a865c60318bd3c6e1e983fc9a3f0f9468f4191859a202c40687710ef20ba40c883229af716b434b4cb3a4c64a92136d17904fd0126024826c990f177434b4c0f981e2d8c1b08b84981f0d3c1aa8b6a9777002c009808c965b0a1414086df80822062319c4750a2910d600d800d017100c6020803f0609001631986df086a00145e48b2d0696487c54783d908021e2c850909d251e00c46594b2d886a48ec3198bc9000a487c6bd49dd817a398a36fcc0f1e3610d41e680050dbe3204865921f1cb11b7e607923b190e43a478d8435000a1a4436f82fd17762cb472c8f6d1e8609c44ee4c87981e48ec6578435079a00146438c81151e2cb47b250e99e36440421a4f1b981e48ec0768005017a10d41e68c810d222eec59683852476303c6578f649e271a9c7894c0f886a18cc5e4c3e90e4510361f486fb08192cb616389dd965a27725ddca050a6e2eb2074c3d30d4e16440744bb385620ab4035917496671ad48324a1f803a003c05b49cf8b2a0f940e3472b879a1a442bf86ec8c630f9460744358c622aea0a1c43502864442318c63116661c0492d8f748c632ccc4e78005163618c450f92bf243e1caa50fcb33000a287c1a5923496672ccc50f837b000a03b44dc80771ba2025478d8e590972432a599c2c521d12bee2be84a90aba13da50fd24b21d22eec9258a8e939f273c88f8bb30c62287c57d800516660b1c1dd83d706e22f241fc51939b9a00ec182511fa136273c57d80051736492c1bd8a1f23b2447a6bdcc5d1ec9273e00289cf243e35525ddc2c71aa9273e84d89ce9417282c29e85371775282e50c85351415273e54089cf1af600148c98d55244a0b1c3ef8ae6939f273c540837b000a486451a89b9223f03b40a980771e2a447c6e84c8781da02f48658e5a939f48ec9258c8715c62b9c4e783571b0d321e91d924b000a2a046438caf1eca496e1638a8e995f32bc5474c8787ba2c6c64389dd077a49361fe90a32211492e3199245878a45ba91dcd7b21c618cc1f48d7a8e572c6c4ee872b16611b5e13386d6a46b2c6c58c8b29077a48be1ec859107fa42549235225940a0b1c4ee521f85920b1458d521b8ca2030c1575219858a464a908c4cf241310bc88851d9858a2cca0bcc17925754746063874ca39f07dc0fa82aca38740947db82711cf546f685583e50b2a49aa8cec0e325e937361828dcd0411464e4ee8ac50fbe2c628bbc6d1237945b61519196a2a7133c2be842f09dd05ce0bc817300454506897806f05550c761ef85950f3e0c740e34c598d9e3162897c2b105561824110512d8afa44b288cc00701c9) (ReplayFast.packedGroup 6 0x1fc00b86d10d9e07cc2e485e104063444871895c80af00ec050845707660e8402b841f0b660824620828527b219ac9e98d5680af115c01d80910766158c02b80ab9882500202bc03b08ae024c0c5809101420ecc1d083a9075e157c0f98023022a3104087901905ba322c09181ab02c6464c8978285265a02a40558ced184231146a08c6303e2015c20b8132815711646748d09045a34a2050c4570e5a02ac01d806701264d8c21083b30ac607cc2fb810f0142008c80c81ed235140661d983a1040a082c2f382848e5b1cb49fd846b1a8a4fec80c88b681571cb45f98457116e17b41d983a101564f52a00c10f01411cb6232872ca7ff10841d98563074207cc2fb809301420a1401181ed04091cb69fd845708ce2fec033872d27f6119c5fd845700ce00ec9b1842103e638441058cf127fb07c416e80930316105c1d98563021e04446248c250142015c0118c8b022a319c099c4df02654fee0f985e124d523b63338d66905323b42638828a7f31b249fbc6c51a71384636886cf084238429fac6c71ae51f9636787e48ea31b3c3a84d618d8a35829f9cd610d7635929f7c6cf0d9a4fba9f8c06d01c94fbe17e8bcea7db11846ab50198bda4fb480c8c24a7db0ecc1d080a301560a129f5c66f1acd4fa63378c0ca4d71b44367842124d54f9e3528b3ea7bf0c7c28293dea7cb354c22e8c0c91cb1a9447253e38a2a1ad29f0c45f1a594f7e1478b3ea7bb4d4c856894685cb0b944dc93db946a076c54753d988be11946a053d7897e10ea9eac7dd05094f4e22c8d44a7a31c1c64e4e798b5a1ac26adcd5b0cda359a69dc6c90d8234ea2e7c6c91a5917362e785cd1a9922fe25e84c90cce199405e8e9d117e132425e80bd0cce36a49e984c9097a02f49e88667099212f405e82311cf14f4e26191f9099212f405e93d10cc2199c9b093d31ce202f4520826b1d454f4e22f8e98a6c301949b053d18cce3a1a9e7c5e9214922fe25e84c90cce199405e8e9d048609241258e7b1cce22fc3628e829b5b16541f1914f0ca61d2c6d653cd818e4d229e5c1d30ed93c6e1ac8f1aa78f16641f581d2805300a42e9842c8dbf0bf436f505da0ba4f1c71453c9a076116481953c788ce41aa82ec45908c238824cfc2271ffd18be2fd899e88571244017842b0c5d415e82e845920ad4f161b083fa8eff0f642c6877f0ee94f0e58092b2a78349e4267854d09dd3ebe2cb92789c2b4d149734c2fa67a30ba11fc23f1bd638541138df8847f4f0411f82331f5d4f067e5822920094e962c393a4a77f15f427753bd87921b9a852c57721494eee167837724e94ee61e391e4a76f0f2437d8412a76b18042265395a72a14e425c893c8c730d949a146218c721882925c3b92495422e1f281ca843b087410d85ad2115081e1028207000e16b411051d586f247520aac1db02a905661ee815899fb04e467e4c838ade320a6acc3e31ab14ece2bb87a68ed70ec40258623073e0a1213ec76b04f91c168e787048f570efc3d5478787be1e1a39ec4170e794ec61ef8b3aa75f21440ee8836a75b0f0c36c45658b3a15929b8d14d147d24369b888669207149c483851f120514c60088007017d149e293853112194eae2998a3083db04dc0f645658aca214221fc5e9087d05561eb815499d70314675533d8022001c05b4e118c1e17226d5d33d1b2636ac07e8e3a9c1f383c22d8e10a753414c22e905888a716b422953a7879a1bb2580cb0110214e9638e859ea747161c95953a18b0e0f648a5411d823a051a55fc1f3157d331e1e58281198e0a129cfc2bd26854e7611b8ce099bf0f648a14245848a337a9cdd2ad15054e662b78a9ca72f0eac1678c68a70b16749c2413b89a604ea9cac56d127d4e4e6e88f6b046e3d52608c1bd18212fbe322872a848b2fbc12282491a6137c621285c50b761acc28946118c2237c2671c3cb0402338c1798304a72310942e285bb0d66147255fc1f70501252e55f82c912951dd61de877483db135c0f6538fa71e28fc1608a38a71f0b1c15d8a52a71b14e4438538b8a722a4a9c4c53914a94e1e2b6856b15414e163ca93850b3a1e5449853858ab6245a9c1c6a714fd1d969aa876485e70f2c1795381879a4ba4376537f874a074a308c61126fe08c41238df2a6ff18446fb822d1c254df621d800d0b9104ee168813aa6f716d42e1864e83db0b440f65377a6ee078c9bcc52915194dde2948a32a6eb15bc2b68aa69297252c1618abea6e715bc2b68996a6e3078c426536f8ade15ac55a536d950e078c516536b9e8a09c47bd525d87964972172c2e526d628a4172c1e905c94dae0ee89aca6d32b7c5ab4c8b8072322c049536785a20c3256fc36f15bd364e07b80f31b254d961dd83bd1499285e29d8a16a6c7019c9b0c03b01213f264988fad814e28b250bc5290a66285a615c03b1a0d0bd617a8c2a9bd306c417d81b68c3737a412582350c3537a66f48fad044e08fc30d4fada00608a47094de99f923eb41198de8a6bf167457b86eb12754d761d5839d061937c69ae8ff31fee092c6f8535da6ba381411a8dfea6bb08dc1199022a6b70b4409b8122a6b305ac28a53578bc2483a9aac06900d6087a9a9d0af1276078c4984aed844e3d0a4afc56f0ada2bb24aec95d12bd31f686f8c7d07693d76148828d1eb92c063d9859e92bf257c58082c512d1)) (q (ReplayFast.packedGroup 6 0xff2109c32f23dd07c603287da8307133c2ea927882971a449dd407d80fa3c642808f8e80fb13fc27e8f1e80e701cc77684dd1ddd01ce27084df1f0d00d601a842c805300a42f688b707660e84039802908f211ec024807d05fa091203ec0290bda15442af807d02c613cc050d047097241c203ec02900fa11e405093f71a610286014807d08f24fe49fa407d80520e842f688b7076601ce03e93d480af015c67082351a09015e118824719c900a601480570142188c0c180730426355c6a28bfb0ba6052c2fb81f10855084e9fd8bf708fe46b433283190426357a039c183005201cc6ab802927d501ce0c193fb1a2201d4122822f00e633c20c1c183052a0ad2040c06301010ad601482b508a6173a15ac2b508a710ac6008667181910ae02b8559075211d49b191f9021e1c1c65842b5a7de00a46b0429583060a5401488ed1abd0a5614a807304924e7214ac61300ea09120c1c61303060a5412282b5052a2fac039939c856b00a468642958052052c68642138076194402b83b30ab20ea49b08d07012233b462282b500c60a545a6896b03ae031c566414b80ae15641d4814a830702843118183042600ec033847526c6043c18c93ff08a60822109c21304922fca039c5590abe183c27c807323820cdc3934213830602842e580570856084c1248bd30dbe301435d8c0904622c4c5f342138c2609120c1c029048e08c41248d2d19da060c5fb40a1805202846ad4183a3e610449f940a183e610849fd80a11a8a35ac2f38e111a2233c41178bfb0076019c23a936327fa082a050c1f3014238442f391b108ea060a050c0570ab20ea40508ce1046e2fac0a5c47526c6043c3838ca08143015c2ac83a9046209245f3847526c6043c9e840298052146c6a284410296120402b85510d9a157c05084ef1ae6260436384dd0d7a2dbc6988d7705f6084a28dc14b08821b3c2ac855f0d8a1b040508c051b1608dc3fe8cfa83072ffc1248d148297028401485510abe13bc28d8d451ae6052c3638d30829713742eb844100ae1564366855f0296319c01987970f3a458c39d81830a2a322427f91e90d062f320c1c03b00ae0ecc2ac83a900c617bc0d5923319e2024c08781110c5e13148539019195613ec0c1837505c9146e2af855109de00ec02b83b3075217c42e686c51a9a17f433c8c9127f217bc28d8cfa8bfb015c3d28799006631ac0a586c91a71052e0b182fb0296179c18c92288bdf01949198335021e44bc61e45e18f6a4c422d3d3cb1971146e1188d1c872f1b3c306871e84273514633851b0f2e1d548b183970bde18343028cf11ade017c317916b09f6084c35a43978d9e1ac435984fb066e18bc67842138622194c109414b80760bec0d68bbb029502862f580a083e310ac6124163808a3c42014c1f1098e169c35e81630b4e1a7c2f080a10d86472c3d2879900ae353469c80291e7a137c6354029805219ac1cb45a782c6169c22086cf0ab2157c6848d4f0ffa08bc67445a78abe15442f080a109de058c22086d107661b3c2ac83a903e6169c2ff86b30d621ff42e492f90cca19bc19c82ad0bfa33ec1178d1c8bfb137441588c90d8e0afc81545a78cde36321cbcd7f0d7a000a050c6cf0d9a420c05041f182c619bc6c286031a0208bc69241638cd64fa42f084410da20ecc367855907520ebc2af803b08fe46b48ec8665063230ac04a809100c64d8415a83ad0cde17fc28e834902c607c4692431987660e8494a40a18b4e1a5202bc45700ae0c641cb91290bfa02849f58318872f0c643968feb072d1cb618c80a127d6015c18c85fd8cde4f921cbc5630aa20e5c45b866b09510e5e1d983a1072d0c6618c805701424fb45fd43198142015c235845f17ed04ce3ca9385128d0456375935f128d015e050803b022a4764024805727b2355a02bc115009200ec8ec805700ca116418c8d44822b015c030806300ca0284099845f02290c6667482311a110456050805700c20194031811508ae025408883b3002e0e8418c8c89235a19ac142431982660ea42ac81d70da21b3c2af81f3063233c461b8c9d0bc217242ff85fd0a3a33fc5c88cf8863304cc1d483b305561b443678559075e157c0f98319189230ec2f085c90bfe17f41a4851d18a64f7c627431982660ea41d982ab0da21b3c0f9872d038a0c6414682951a2234642f08d688e5b0ea42ac81d70da21b3c1d7855f03e632ac2f085c90bfe17f41a4851d164232c218cc3a907660aac1d4855903ae288a099c3a907660aac2ac81d7188a33b46428d0d194e0a340e28a22822b0ea402b80610ab2018c0eb8065002e028436883b30d9e0ebc0f9807f022a31146768c850266355c2f085c9055634342ff828d0692359418f8b3d12ce031c564413380ae02840328ced046a04ca08ac45f022904ce05084570aa2157c9ec93e1208e1044609411580ae01fc1d480610ab2018c0eb806501420ecc1d7855f0556045409985ff0bfa0d2428e816303e2346461d8ce1164231ea0f8c3a9075e0d242ac81d703e231dc1168c7e83e307c461b822d187d07c60f88ce519fe33e4282831905222cfa0f8cb21045a34da0b1c3a90ab2075c2a8837b0cde16949ee8c9d186232c45908c6e82670ea41d982ab0ab2075c6248d11191204cc1bd8cab038a254a099ccf1045a34c208ac3a90766015c03080650556) (ReplayFast.packedGroup 6 0xbf404b401d8632224400e8836805f131c01740eb86ea3a82010d0cd004208e411e8225200500862e982270d110076010801d0632224448a881f10aa21442c480eb112e15bc2cf87cd2142328c43f40eb863222442c48bc90df60c4c42d8b8910f100863fa8319112214a4444401d8b660c6444885bb0982131c2c3884b0c3200843fa801d0df615943e787fb005622d4480914d121100763fa84c1072617042dd85b30842005c00785c5003a4c9404b86710d66193c5e480bf01d6044c197c1ab0a31008626084c7065e16ec2e286b1098e0f2437d8bc923ca4874472850300410cbe01585c10b66193c2dd85c50d62228c197890691b349948f248378a7620da464c3e30ca6032433948a3920222d43158908908b0ecc4c040218042005c0c485bb04460074075839308423c7c7c78f9d1d7a2c847b0484386f24562416d0e7229920a611d8225047a37da1c9c393102b0c6444846ef9f523edc1178de48ba73fcc11590228b97036c3f045658b3e140e015876c89bb0de490244b183c2315a1c9c4dd1776199c42586650ca20e4c1f2914303c2078c2e988288727137421083930962159495f859b1be112c626e86670cca174c46481eb11b10e4e2c384dd1776212c3288cdf2286167c47888a307260f7c3e687cf11ba42743da86ef11e6121425884ad0f06030c28187e111f1137626e83c51029102e1e2840a89bb19445dd86670cca137442585870b3e1f3484e86ef0a4f1b047cb44dd977619442e5852709ba211442145278b96199c04b85270705205633385c10b76494432d45278b3a149c95f882c8b9719843328667102a172c9de92e30afe4d025f3cfc51fce08c47da4be1a30a4a0a2e5c5b30b8a1a5c04b837917c2172c44b4be18b7617143598bd3a10a1b0484748158cce16ec21085c50aca2054358886b03d6236444486a510fe110c84048d9903e21c62638870908b21142b683d911b2450a5e6c2c503fa399a50fce21143e38a25ddc4b9005d2e4606191bc967f036c211451b81b644ba215c42b0a35287e22d8e2e91cb1a9c472498180520a024b5c02907660e841404915903e0784428490382aa428c45d48ad915a240a489c7b10fa1243e1618de091db0f3c3738645265e4d02189c4c10626287a46cc1e9106d235693087ce919314a447c48a58b0a1624452485f9fe24134112901e909715b443c482d8a7614a4425482b87de05a475048158842166c0b592bf27211fce0b885188dcf0f3c32286e68fb70f3c8af47a587aa0fe23cec1fd05863eda390c7212752384a3ccc6831ee11d562d985c50d2e1a6c39dc57f0df6191497147378c8a2f82396c6fb0f911c9e85f88ba8d770f6435d440b86ea102a390ce0f08c611a4828471f88ba3762381c6810bad1aee1dc926d24e117f61ae8211200d17b67e08fb1045e37b22ebc3bd21a117562cd93588b9f022c0dc45cd8afe13c2215c6810855172e341885e89bb07a4435442b8d06235220ac1510d3e14621fbc3e725050c66261802e856b0dbc9cf40fb856a03ec0808e80856b381c07f8da281eb03c407a8da2832f36ec07d8e4882bb165c28a411787ba4422017c8710057045c015802f09ba4562017c02f08b2107c22f81171a8a10840f783190ba5045e29c889081330fac8464059a06e3eec1388e7c805f0ad40178421083e07bc20f842120ce35042dd85b3002e003c81680591fa620b4118900a80b3107c210823d205900be21084651aae107c0f785bb0b66005c007802f20b240d411c822d1fb220b4807405587d2459a015c02b10d500be232842b08ae005c007809108423e2c0878111005d00ae20a845f00aa173c210841f005602640f78d450632065c02c85ca813319bc2e7402b882a117c02a85cf083e00ac33780599f0a0fdc817402b8b9e00ac33785ca8057003c00b842b08ae024c0c58111021e03b420a845f00aa16cc20f84dd0e161f6c7c2902f1db23a3c79a8f0b00b2026427f81c5022e00b4015815d1faa1cfc104872123e9105602a85cf08ae108420f8d411a7e0c649c68890832f10ac22b8017001e023c0d581ad0a5a14e429a85cc80ab1164232841507ea01540cb85d5001e115c00b842b011e119422c85cf084219bc2e58d57035606b418c8f0d0a5a137c29c85cc8bab173c22c8465082a10842ea40558b9e11642328415084201542eac3f70cde40d220ac421056a3e2a02ac46508b2173c21085d500aa13747c5405588560444087846508b2173c22b84210baa1374017cedb08423a4c04c802f082a005c007870b0fb63cdc78687f300aa045c39b88150e0517562328459084219bc82c45cf8ba6173c26ec4570856005c3ed800f0e1602442dd85b30842107c8d2920f099213d428c84dc8ba7107c2ea45cf8842107c2e785d307ee4f222eac5d508b2117c83745d58842107c835846520f5174e2108f91083e11647c445cf8842107c82b45cd8842107c48781831229172e20f85cb08b2117c82945cb8842107c82c846520a116861f892868a4f4ebc448442b883e108421584530cde4172229c46108d6119c833442b885619bc210841f08a6148622c845f1c35146e489868511b1137629389150a42243a229ce19085b1194711442b8842107c82e442387e2429a197c6a500050c6621184250b42168c2b342b588ae16cc2dd8618852b42746ac424587b2))) (q (q (ReplayFast.packedGroup 6 0xaac86e85d304fd1a76279869d09dd1f1e2cc87c69013194c933464f83be193a400c1db12051ff61e686e88f5342848a7461d8112020c011400f813600fc007414f8c0a440c30e814e806b176426f80348eab01b422742898b2e0a22007c00f21511d46007937c8e83003c9c0472f801e349a38cc00f18f905ce00781728e17003c6464707801e31e2382c00f0e091b4600792b88d1b003c5ec417b801e05ea31ac00f222918be00786348bf3003c97445ef801e4aa22e4c00f22e516ee007868c829f003c0a745a7801e1722011c00f0045158e89185b70919157e03391fc8a3742f45424517807a10e202bd2230686086a019c029193100b602b8033005a145c36785590abe1ff469d4517a362015e019802d00ad0ebe873879e875b48f428a405d8ab2157c3a893e28067017401943a986ae49321c9c0290726330460d82711a290e5e301917e806700b40148ccd1a6208e4688402d80ba00cc1d68d57072e2fec2ac83a9005a018408783af267232ac3b68459246e35121d7c10f012900b6688839717f600a466683b3074215641d48c49075e0444612827f1956429c134802d099207c2016c029199a06ac0d68c89005a319a1d7cd11075e31246ab839717f615641d4855f0a2e06ac99c8c890a2a255c6554517872e02545fd43af989203e465543ad806601740148ccd1a2246c42a843979a2200a411d8ccc83e316ec5254033875e00cc055c029047a08c465e4033875e02ac1d6846b00660e5c0f883a90ab24f2c19a83af020219b428b855907521c1c01483b307420a042d38393021a24f228bc0290486336a0f8c3970a3502ae1cb8559075202ac0f8851727b24f2c28dc6c1196907c603283b3075207c21d7c5f90c5e33820f8c33503561c2c5818c3d0a360252055c00f03e201940fa83b30ac60ea41d7855f007a48dc2f780ab244118be1cb86c11a4117e611580291981154611e822519e1147644e82b71131145e2ac855f23e6145c4044393805214741c98cd08a3b09ac1348c28875b00a411e8be2872709bc60a415f80523384660822917d501763378033805233741d68d670e5e35e438c8c6d00ba354c2ec845900661e5c8b1815f1a02017c31791b509f620046c6415f8eaa0eb46b3872f1af21c64636802919ba01746a985d908b200cc3cb916302be303426f855f0aa213c48db851d23e632541c98bb882bf00a466e8229239634041cb8d8c80bb003c1d68d670e5e35e43aa85df241e36342fc871918da00a466e86d10d9e15642af851309fa205402e89050f5217243a086031a0208a402f8c0d007a1c2c64a831f02bd20561d68d670052337440a8d01044a3492400c6cf0bfe1ac228ec5590abe147202ec62f088e340402e91b7192914768db83970a391cbe40f8755072e34041188d248b4f1a9c58a43ad8b4e36342ac83a9075e157c1d68d530e5e325428b8501101234041a4831f170e11942338d7910023032397c5a71b1a1b047708d78875b169c1d686010e5d207e3608d8c8e5f1cbc6c643ad8b4e36341d6872f8d8235e21d6c6d10d9e177c1d691228b4f15641d4872f0b4e207c6bc860b23f61b443678067075a30342ef84671aa5207e305881f0892303240fc029048633723aacd3d00521d5466e4815801e07d436886cf08be11646bc8d530c06177c2e4408f8072018c0d3808e8e3300a466e87191a7a1d5611c8d248e3334940148cdd0476089460681f11a011a2626784ee8c9f308c8518c568063003c1f68255059e431467381c10ed600c40119355244917062e08a4a8ba7003c2f38718831f003c0c780868b8b4e4c2e28dd9045e3d622e2c2490462373a2e0ca2103c628fa2ddca2103ba269218cc38b07f9003e18c8891001e4e32212cd59213e453a066c377019910861a5829e86270dbc017c2c90801003e18c8891001e1094452802f0626108426384b90ba6167c3e6909d27461a7c2dd8519082a05c42e245bb801e0c6444893a3005e16ec2e0882f279a242a2e9c319109622422e2c4250d4e227a2e0c00f0632224421288a5256916ee21286a5114d16ce1638de0884b20541898421084a14a42ea88888acb0fbc0b483771d4100be007802f063222440f5881e8a0b036c94e400f801e21aa215c0db083f0fc488942238772088a20ad0a1213a424c20a92b2872714146c6422386c60ff20acc3f1247d03ae2cd8b3e81c3030c2b2402b87ce03aa00eced32632412200bc3e921dd003e00e85bb0b66005c00785c5062600ac0ac841f08561acc11180e107d61fd487188e50eaa082c327839310b60afc7fe821110c90e4e4188683104903860ac85bb0b82107c2e285b301c2005c2158223063222441c98915103e464442d442b86264ee400e441f862600741e383930b76005c1f490ef23ca08820acc313003a0f1c1c985bb23ca05641f4825518d1056618c88910b76171400e83c706264794359802b0b66005c007841f084a088c0ac83eb0fea102487188e504161d542e9854d0c9e13bc215464fa03a3fbc112904a8ba716ec2d9841f03a64ce40d484c709ea186445641598632224445285bb0b8a00741e3831323ca1acc21085d310ca214495688110e96422c0ac81510a3222222e9c85b10a2032c43f45659eba463a281c5870b3d0c4e18c8837112100ae00e800f0c8a4edc37d93bd11da00ac43883c72302) (ReplayFast.packedGroup 6 0x20ec0a98f29044a3cb241cc1f5056e084441c81531e59227635381f51ffa3cc4108889d02a620ea3a8c5c701260f9c2de86b30bb21d44353835d20511d4604985c707ce16f435985d903ea07cc353835d200e08947e745d981260f9c430439383ea07cc7e2899f205502ee04983e907ce16d42e381f301760e4c36986970bb222c446788c5056e07f47e045d98b6a171c1c986d30d2e024c1f385bd0d6602ec1f481f30bb222ac46181fd0d4e3fba2ecc5b50b8e1b4c34b81f504221a9c80e45518ade4eb21c9c09307d62134049839307d2215a236c65301964b521c9c85d0b2a024c1f383d1072649f40f988b103fa0adc7e2439381260f9c1e8927d0df623aa07dc651003a0a441478eca817702ec049867f07321bec374857f10ba1a1444040bb812623041f583e707d202ec341885c8177235c45488eb119a0efc0dd859504a61e1a049c00d003603ec049802d08da0e4c25c84c7017511b607d83a11609057e37f840e812707cc04985b50b8e03ec36686971182335c68e81f5044a33ea049c0fb07421024236837b06ea03ec2e385bd0d6607d40f9809302be34041128cdc82bf07d40fb81f30cc619a4156815f19aa32f466d828f0d4e23120afc1f5044a33fc67a86a704d622c2049c1f50126057a236c0fb028b07d40f980ab1a2233041158ce0815707d40f980ab0aa2333207dc0fb001a006c00a81f703f20f241da8087276e02fa049c00d002a024c263808c81f717644888957078a051442980fb0b8616f42da85c70d2e228c23684f5130211ec3a848a38b6a171c34b800d03e6006c4518111016d26062ec8015098248da4abc5d903ee00540fc83b5010e04444844145801a007c0d6814490bf07d40f9885e9223214c20483c503ea171c0f98021190e21740fe81f306d2242c7e648a3914609c41378fc0914739bc1358e828bb303ec2ec8911114524567398d990452399a488c3c5122216d40fa85c703e61a5c2f6491183ea07cc46082ed04d6240e6f7822f1f69228e20785d983ee07e42ec83b503e607d40ce45d9880e07d40f9866f004111b645186830bb103ee02590df01f611b4203823f83ea07cc0108669047d17b62f689031ff608a47044829905223f241ec0db055511b61e285b50b8e1a5c42e890b03ea38d4826822f203d0b8e0fa81f305c23f020ccc1f503e62f9a07dc04b21be0f1407d846d0332101c40d885d0b6a171c34b885305c6242c0f98ff085c7242c2da85c70d2e0b8c82284c126f50b8e2da85c70d2e09a40888ea485c33f8c1188fb08333066440d42df9f9640941348e888333066404b81f503e600843348fcb200a0894812419983ea07cc01080970b7a16d42e38669190e2c74006801f03e605140cc82e110b906660f98199107a0b7c1718fe888db0f1423648af8dde22b66ff82291fe511b60fa81f703e6458423688af115a3d2c7a1865d056e0ab446148ad915e07cc0fa9161001a07dc00f88ad044a09a415b8f5b1cae230c32e8704915b07cc0fa91611eda19a47ba446d83e607d48b085b503ee171c34b846d0d0623040fe8f4b1e86197415b82ad119911b60fa81f31ebe3dc41128f4e85c33c1c78782e11df503ee02590df01f611b41628852913322b4429446d9132101c7ba40fb801a006c07680b703ea07cc236891101f63a047df8ff901e23b4448a822b20792456006847f1a0d2446006801b01da02dc48880f103ea07dc00a81f3003619ac33082ad01ca3b0c763822b1d9d24460fa81f31cce39cc335822b1cfd11b6006801b01da02dc07f80f908da07d40fb8015003619ac33082ad01ca38fc1188e4688db03fc48881f501fe39dc0fb82ad08da3a7a488c6671d45242e34188929213003400a801b016e021a013c1f703f20f1c55f80270769241e32683cf157d2416486888c920708ec1128dfa8347066c0d081a31b89127e1e3800d03ee07cc00d849f157d24063c58597267d23e60f28866832f03b4472884c81eb03d40cb48f38b7a0054261912291e316f400a913091db214c053887491cb219c0ef881a91bb23741a8834d1081237641e835711a1230645786831181227e42988dd10cd226644f889891bb0b1c72c48d3816e3962452c5c30b7a196c076930b10f622942b08856916b1aec42e48ad915a3d2c1348f6c915b09c41378f42914f190c43a48a5909a031c43d48a391ae1a1448845d98d02234a120c24101da0c442ec82c500b6226239ec1690d620d222ecc0ed03ea07dc0f9831122c2226402d82bf114622ac1f786650559016e0fa8f5503e63d0c0fa9161001a00541148dd124660244046922d244e3c5422b81ad1ed23d9c02d84ff1dd2176439e48a381da0b2415f88b311560fa48ce489983ea07cc7a28f57044a3d92120c0ed001a00540f981f52346024444c80ed001a00540f981f523460244113824108fe3d6244fc1f503e62bb47aa48999e8208d423f8f48912f0b3498147258d221c92448c6a7130d22262908e18908b0ac48e7870a876700a41d9884504fe197c382487f8022001c05c487987d64b82438cc0b038d21ae0a090a490cb3dfc3608f7890b70f5c1608cad19d521561f891268c430974310485187e2036c0e7484b8c56207a41bc7eb0f1518e61dc863890630ae43f8482f8bba4412412cca3222e100a40fc3bd25420ffa2e9c2550ba5205612a91130ba7)) (q (ReplayFast.packedGroup 6 0x2216014898a810300e40404881878e485a344c5770d11052e1e6814a8bbb17748cc487b8b2a422a43ac02918e506461a9819090e300dc47d467d91d219f213ec79104f9162e1f6930e8a0f162c283476387aa1d8a436c2bd199d218609e8ce290bb0e8c9cb485783c64d22074c35901d109ee014827a90a7162c67b4277878609da426c3e316e10bd601482f4907f03e46c9461b8696186a419d0af2159206e1ee911a8f830f9c39147a9853e1e2a3abc3d70b65134e26984f08e6f1ea43e6443590a602dc21a88530e6e0f1c37445c386a6170a39bc6e90827003400f885724a20fa41d984128e331bfc94b443590a610d405bc3cf016d10d6000885310ce0f1c55f8623009610d433481f503ee07e40f980ab076a1014010443583e607dc1e38abf04fe191c21a840f07ce21840fa81f3042206647da865d047603ec0858dfc81f703ec771828d20351ba600088668dcb1b3498640bb817600021a0c3411175196e0fa81f7055a0aac3288b908b870b3491a42918c620a4485543f381c20fca0ccc1f50332170c7ff822b2085170e112823d202d1586433884d03b620ca138c1f503e61bbc112823b1be5009e01380928177006c40d40b78c8a2afa00dc83f017602dc00d41978b0a452a05bc88d03d6219a00dc83f01da00340f9801b04e20a1c05b819711da227a0cbc83f04e207cc143819703e609c41438643113203b4006801b03e609c44698287879e1cda138c0ed001a006c3ab827110f6032442b4271850e03b400a801b04e223b40728e3a84e30a1c07685c30b7a00540f9801b0c86039475c8eab1c7609c432d88ab0ac222f2143c1f703e60f3c322828688270fa401343f39d5a3aec1478eae84830d2c200419785920b14459412183ea07e434f86a70d4a236c47b817107da0d2205dc57b0df220fc05d87a7032d02ee41f92930f8203b40f982410242104c1f980bb0702396c429936b014e229a209c6f90af60e6488181f503e619ac8b04121907e1be42bd812108261ba437280ed03ea07dc00a801b0cc20ab407281d51149104e076883f02420fcc37c85b50b8e1a6c9d9919d11490fce94986cd001a07dc00a801b079a242438c4121a526090437c857b01da1b342e181f5002a006c1cc91030dd2104c246812107e2038c1d3c661055d04861d38015003603941f991db251a16649d98120907f1f040fb81f3079209fc04947c181da003400d8757816e241c05c47399bea08ac7114145957e19a40a246b7a55e1e2a2b4d09d274514760be931c897f07e40f988a88003000441984bf0a5e221225fc3d9097e224c000883306e20ef41fa85970a3a133c2b483fd0f1642743f5884d0d6e05f498e869f0de6164443d46b787ea12fc4498001106615a41de83d906e20ff43c5909d10c2492443d456991f222d228ec001106614dc44044bf800220cc29d888c86831e2c850909d0ea106a6112823d202500061a0886103521a9c00041a9868216f42e386b2800312fc0d4834110c20d6444983d303160fd40fc81f31f9e147416e856909b6133c0a0830b060a3c2433f83cb0002214c39c87c10d6e2c342b7890d16ae09ac2eb46b789b613ec2de8015111a14fc3ab82888ad3224c2da85c711021a5441f44bf868221841ac81a90b7a171c35b88850d5241941fa8701097e3dfa28ec5b50b8e1a5c42e890b20c506a6449834110c20ef40d488850a3a3c6c8ad878a8a3b06a4442889d097f0d0443088850d5216f42e386b706b2224c1de84c910364d0c47984c3097a03fc436843510f6110c74b41a9868221841ac889307a60ef41fa84bf02a206a40b5884d0ad2223428e85410ae621c444085d911c9147644983bd068221841e98359097e05440b5884d0ad222340d483f50a3a23942ec88810bdb4a9c24d45d98b6a00342bb84cf09e213149eb451d86b2224c1e983bd1e3614743c690a50ff633122b4c3f5121a162443844bf91260d042b4888d097e21842f6867f0d0222040a085bd0bb213d42af81b08bdb15bc1ac83d3077a0fd441d85d7100a0af4164879310ae206c78d817f121915a644985bd0b6a00542e385970bda15cc2ba8569110221d434b8141099e49e490491228bdb165c1a0886106b2224c1e985bd0b6a171c25f85ed0d2a1acc8d745ed83ea07e40f9886b11021a042eb82c30bda214c0d691e6897f0d041fa837e8683224c2da81f503ee171c0f98341110a05c425f884d07ae22c434b885d06ca242c451888d0ad2175c16182bd0592217c2f6885310ae206c1f682ab055a042c32f82828ad3165c2b48573110249e44788688916b132440d48b183ea07e40f98377043e0e64454c305028236c2451c56f03c61c9e1de83650e4e43ca25fc341257e22121a0c341109a49bc44e434191260ef41fa83d706820ddc42e890b0a52223445188e5097e447c36c44bf912615d425f887491470d041bb88b4913b14a4446434189f616f42da80150b8e0d0434b885d06ca242c887905b09fa1ac4831434189f60d042918880868316f40fa85c703f207cc0a0830507321ac41a0483f8d02418a41dc56f1b1120e615c83f88ea318c490d90aa8bb316f42e386b30a31147644090d5112505fe0fa81f707e220f205dc8dd119e236c1b1883e8127171c04983e70b7a1acc2ec80bb07d20fac00a801f0ea20dec0bf889d0a3a07d40f986a71072) (q (ReplayFast.packedGroup 6 0x221a34ad28d02d646bc267868d8a2a182c187462f8af618ba31ac635110519e6318849301e61dd232dc1df103918d6261853510dd171e06385c68c5f1be42d2461d8b5e12322f7c3110bdd17ee004843a8bf31e2c964428d86460c941c5828d07f510c621892ee8bdf1ad435445bd8f0616f22ecc6ff2505171e20c841b0b2644740e445bd90164a3a2ddc3bd117516d6850874b0f16204445d86c3256516a604581b08b4f0ef46c486bf117515862cd92788a9304840eb44bf8a76280a24fc25507360b5414090dd0082005222ec49f20de117483d449f88d2118c8354291a1424274148443585c6150c464429787b6084415f8296872715d42814331883610743c14103890a07243a287490f5e1ccc389849302061174257431f86b20d7c1a989ee860f15bc93192ac85ef0f641de856f07fa1b0c363925527450bbe0b4929d035e034c06b805e85c70f8c3299142853b191c87d4277814e094c15d854904ed09c61dd93a0847f094c15d829c845b1e443d985870ade167a0fcc0db055d07d653389af02562a5a088c111267507ce0858ed48003000440a419980022272007c001001d05fe000861c829f00040a74031800200c20bdc00124d505ce0008740828b00040b9412180021c2a05dc0010da102ae000868c812700040bd405f800218d202dc0010c5d00d600085f8804f00042f7402380021f5200fc0010b75006e00085a6802b0004011400d890a214a000c00d002a016c00f80010df21ba2000c1f303ea458400a805b00022fd200ac1f503e600340104001802a0dbc00d81f503e6000401085bd0b6a2c74138401b817600560fa81f30002008400f80150036024c3348abe8037006c00a81f30002007c2da85c703f20c1418381410d2a1bec4334015802a07d40f980010042007c2de85b507320e84013803507960f344598619011608fc25c88c4806b0e641d080270037234400a81f503e6000401085bd0b6a1864045836904e100564698015093e209a00ac8d3093e0004469801b002a0f2c25f4015803623fc00088d304be10d40fa81f30042171c4688c8711ae0da402f8fcc80030004006c66f003d00060fa81f30156158447e8001011602ea000c00106ee07cc0fa80ab0ac223f40d68015001a02440a281ab02fe16f42e380350d66048201ac5bd0b8e07cc1158f23063e1acc01a417f802a00340f981f511fa02442de85c71fee3cbc0a2831f2585051646f85390a5a14d447388e30bb22382055c05b00020ddc055412183ea3ff43608ff68157236c2de81f50b8e1acc3538035015641041158ffc815700d40fa8225047a405201ac1f503e63f0c7f282311f6500060f981f500b6000400f8561086a0adc4638121261202ac162825f045a05fc45088d103fa16d42e3837f07da437c32d86e305c6235c01a88fe8243016c00f866306fe0fb48e7405b803e024c1e3814500b500060008866816f3f047fd822b207d016e00f8405004d00d605b801e800300d402d83f506fe007c00080b78df21cf4482405b83ea07cc65d403580020fd400f837f06221be439e89050b52016a00fc121016e024c00f801b104e22cc19885bd0b6a066430c808b10820dcc01a82b705ee231c0bf82ef114100d600f8121016e024c198801b104e16f42da81990c32022c4208393070e14dc3e488f4803f0cc409080b70036003400a801f011a08b41c981ad0069007e2de85b5033218641988121016e024c006801f011615841c98035070e1f240a345a98b7a16d40fa81f3011618648b04561858610d2198c1f503e60bb40fa8331044a104e11d8dfc866307d40f98902865b08bc6f7422d8126209c161882083ef16a4117823b1d8104860908093078e2afc12f88cf03ea003400a81f3086a06641c982ed006a06b4046810b0826197400e412183ea07cc0fb812105ee08b411c8fb485ef07d40f98fd1044a4022090c34b03ee16f42da843503320b0c16282b70c26186447f8827118e0f0c0bf88a105de04843cf880b101a1fec3889257229a1b2c47a88ef0cfe30cc46b42ef870a0fb42b0865a83ef16f42da81f503ee07cc01a8679072617ec1c3838505ee348c692819905da0cb4177861908ee0cc428c4679806a16f42e383930bf60e1c17f885f0d621af482745fb806a07d40f981ad05d9017e0fa8ffb044e409a01aceff03ea07cc176839303323ffc7e285bd0b6a005400f8619238a115c23b9033207600d402f85fb0f2e458c33c8447236a3ccc27d904f0356474a46ec3e32161235e34188d08d531aa412348d38126219a467c1f703e6477404942b38566233c80882291c55233e121822b1bf1233614a878a8e7b16f40fa85c703f20fbc943873c918b23fc31588ee918715bc20148c18d4e091a381c36f0e0522f685084b0916b1a9412348b189361fe484e92b6915b49545df48ab86ca175a377c3f10dc909c60fa81f30dde09c44564045916e011427a45818b021bb2453c60100e2443a208c04122f1091e4538f951ee6092411e82471bba3d447bf84111f42229c3628f9491530b5497548a78cde3e92452c3790d69228e17e8818913f002c0038184913b06fc2f7876a902b0fb412a82ab042a1b341e788150bde06fc90f4815879e1b341f682550ed644e440a4899811606da3b1c2b90ec521b61ed886c9127161c95a452188c21482446c0651da9) (ReplayFast.packedGroup 6 0xa1c1e7864321ba010443e88188c4b2a344a286250c761ba2312ca8d07b218941c98945079e191431d850319be1f3432890a10c920a1c12a90dd008245e415883f1111d192631d8649118a161c2cf93a10f9a1f5c32a909d0f264e8c200869f27060d2c41546498c76192242cc1eb151919561dc8a6e8c93297451980c510ad18ee2b68aa285d3192431d801a82571a1409582e887272ae41c989450caa2162463c6a71705195632a88c7119223461f485d8919f077c5194655928a0e4c32a8858919b346c0e44859858a292232acab7118e195446492dd078e2162464c393128a0afc52e48c7872625141648a8c918b2a341608a5c918342842fc48bd84220d74459d19f10190e4e1c98ab8910721fc8ba48678d323a9242fc2110e850e4e1c9865510be1bfc8ac8379114a4e0c827485f951a19541c9894510ce0f645558a330b22031c0ef885f0391219e1de926f07b229fc55583590fb31f64924485fa1461dd2249c42909250e4e55b886707ea217c1f483930caa25140f08a3321c629bc1838a7f02d20de48f2929d0a660e6c06f80dd156233f400a813f827e06ca433cab7151a25140f5877503d6219a434d3551895217e1c98a8d156e25140f08a5d110628cc1f58655078e438c42cd1e514de0c1c53f43938726355455b86550ade0fa4871850310be1f3a3b2c2550cce19b463482810b5a082a33ac8d508050e4e32a839310d219d455b86550eca0de41bd8945114a091c42c88a08ecb25143b28a5d110729245918aaa8ecb2974323876490b315bc42c90f3060e1fe445e8ae090b32b6468b8b608ecb0f1c2b7894514660314258874d0e8a4e0c36187fb07ce3b343b288588ceb25144418b5d11660de433a48b387d62f1c59190e51661220e441894491571a9c58b488394ba10d45554869976215bc4348b4890ef21dc56980c915e10e4e5468393156e25144418aa291431a9c9f343938caa320c55b8945072602f438b8e5887270fac1e391e521c61ad412383930d4e2e321c9c85f0f9e0e4a441c3930f9a428452e84b114651c5e55180a714911c562c48717096119ce06387148cab2ae44db8655097a220c13d894503ca19ca441c655097a220a44ac6cf2271223e5198c391555220e13d888f1106251416483d904aa07941de83ff193e32843c5878d112a1fec2ba8859146643141d48a7e913b048c00a489595d60ea496c83ed1719040e0638102911f220c13d8945037a0b240f28aa3155615d41ec80e9109e207c53f8a6f0c4625ac8624883910609ea443c8cd1845220e52e894503ca308c3c5909d0b5735645554331866216aa3f6c33123911c3e198870e8ce72a8c3f68a4884f726dc13d8a8c86570fa41e382550656481231bc6230096176c1e3888104aa463400b86370c06317c00d86cf042509ee32a84bd0caa1bfc4a28aa3110628cc0ec83e51556031c2568485183e29743398a4907d219441e3888104aa32fc8c68bb300d643d407190dd04fe0024320827b0415220e37f83eb25062aac60f8a4890fb0fc40de8647079609545f6874f18b225ac05a80ab19ce211243bc0c5018e2d6238ac7150c611ee63dc88c28ec7029c3b1486f8ada09c2433c56f10cd21a61718ba890cf1e443d9840315551ba65248271858e09c233ac6e9172d19563128ab6895b12b498846258a7626da2fac3571899174619883c307ca15bc2cf91430f9a1f3c850909d0ff6328c3cf93ad0db619d42fa85d10c4a1952431c2c92191217e3fd8859a1e629ba429c2bf058a2c1a427c6831155210696f821b00de482a41dd09d1ae920d61f8885503a6058409048278176127a410c0c300a9207692b90e725591f562c38485229e032c32990b28e8f1d1c8a8411f823e1f5240ac3d90776356415c9096863b15bc18e47d580de06123e1c65319bd1ee68a482f68f6f1f5c3d8c79325911e5e3c587f907fa1b1c41d431da21a4532102c3e50376428484e831d0ef90116102923900891e160558bb28f070ef492390951e351d0612a83ed218a32fc62c896b042e02ea388c7cd0fc51ba635a88c0845b08b43ba46a98bd210da237c60108de113220ec37524890b4e26a82d28837007c8a944198d7a1b62198c3310d51105e2cd809303ad0cc6198853910de15b425c8876866321f429488870b0a0cc42cf87cd0f6a1c44061909d0e82107420d8d590f8621640dd8d2b109d0cc6198886903d6078c40e884f082e1e0a198c5850e82106419881bb0f0910663a0880b0f6e3564388841910b2030c32883e905620e748f286e88f0b213c3fa87838a52221a3a0c53b10691cf62cf891322a912d637181d0895b1c4c4078d588833106420d85850959105e20b888f0b0e106420d81e901d620d442c928d018621f43298d590f7212d2388c41908361c2e2c284ae8dd34ab443146e381ae034c00a46d187e204840e746cb81ae49ca354c417111d18d61088324882f105c26186a910dd105e20b8869098621bc37f92cb0c691afe2bd86fd0b49105e25e841710ed1a562cb91ae8cf300b42b3465b889a113c2d68007087518d629a88828a9710ec3444417882e152c2e3c5990c5d152e264884f103a0f640ef85c710f9105e31a884f112a13240dd841b083a15d42ca854b0f621e0c3a287850f22105c40e865b0cf118d6261886f0a7a130c31a8599106a21bc34a86a98a5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a2a245c7e102fa030c4bf8560863f118c24a831f091615a4964878b0f2242843d98d47080615b425c8a2c8ad30ee41b28a2f0b1222ec3c887b312d2167a281c78b214214cc6a38a30891729ac51293cd0ada12e4534431f837a118c24a85030f7225842b483cf0afe0c7c0b586450e3a122c376431fa57e0c7c1c08dc68ad3133c2c2859d0e021a1c2ea8b0d0882182c34f89810fc2030c2b48543095e1ec43dd49818d3e478c8a993750ad315a420149618f72140c24a89810ad625824c0c495130210d429d8a5b0e3a26d22b4c5690f9926069b789608f73140c24a87b914e60f3c2998a6d0afe10d452782550c8a2cb4376497f88821c2a281c4630a0625a62b684b9153d140e24a850314d5118e23185391279118e23187358a722a1232aca6515221cd45444463892a118c1eb8539152a1954533446388c623da4b0c7b7080523de29c8a2a90cb14e45744735a5e243fc4614709a49629aa31dc56f152113860628b4488c71384267859b037a00b424a859d0c761c240b5868d161a15843f080c10d3e182c1f891e30e6a118a31dc4cf0b3606f42bf8567079e19142cd84cb093218ec2448285074a311a39ac57d277e125c2b347098e021a1a270c4e1173d17ae479843511ed138627087090bd61c761e783f10c760a1c4758411018117ae2ce84e10e120f3c322849509964364955871d24be1ab44b0869b01861a3498391190bd625a40a6918b01464d3c1a582c90e691c76955816b161a146426a830f0d3603042f591848e13138424a859d0d0e4afc265866f07020c7c86c925f10c913865cf849509c2167426587090e39138695f84e08e1305ac323859b07e20304346870912d202d42a449699a5e0a0a346c16b0b361a3458646ef84aa1bba38fc56d27151c7629c83d90e3a14cc5b7471da6de14cc5de8b4f0582213a343d2bf07020c7c7c044e18d3205241c0831f1dd63df429d84e113e61a0c50d4463a6ea1a1c2c384628d0f4dd4234c5872785118e2cf86870e39116e231846908b61c7a234cf8b08d2375a231cf831f0a118c6ea49618fc21aca4abc03d008e06c24a8c3d7249524362c491349217027c246431f921a0c7c48549138806167c2c4853315dd243618f890c92230e047c0490d86e20d944f6490b93ee0dac5af4909975e2db43408b68920f0b6c2dc8220920b14cc4cc842512dd240e47f8533130923fe2c38b01255923ee47d895a8e7b4dcc4cb873d133923ee4b9842513391ca62a7872891f314cc4c7464b8a66255231ec5330a7624a200dc64b0c7a006a426c69f109923de9568b3a8d0f0f8c9d8454987e21522245c6cd0b36133c98e85610d0e159c30586b3003e1f8424593f088bb117450f48f58032135c91548f3a55a2e02066c171019923c63eb879315be00ba477c7d70f26492a0b2c16f02c923b62998ba691d7191486e48e78a7614cc50848e585aa1b92471c53317812386220851891b710d44e545038f6e140a46ac48d0b7e16dc359486d874a23a42e4475b8b360fc485381d302ea048224ac86d0b121d6c2ce849527ba04cc1f288d504aa481496e84dd069624dc49c92ad0d4e0b34183880d101e22cc4a487790e2607149808321127e083c00b865124ee250246ac75b092a167409993dd11aa252446d893711bf0dec96348db90da1d6c49a859d092a4f740998589078e4c8446bd1e5127123563ad8935092a235449b859d27ba04cc1bd9395078e4794871893907464ab4353880b101a1fec3bc88d707160d7494248d78db2495c33f9275128523563ad84950b3a04cc9ee83c723ca234e183893890db1254498875b892a07842ce813327ba1d6c26e8a2725ba28945e48307146d1d6e24a859d27ba04cc0f0875b144500ae0b8802a8eb707841e3875b146e218639186450df61b9c1d28281012e0bf4596475b83c20f1c8f28a27255a20343ad880b0ff615bc8798a2506f607b44698a2d0c8e208c43080af10da28ac15f821100f60d7468948d383c212b451748cf929e0c1c4a8416582ca0052464c53b123123161f088bd81962022436c01502fe25823d6c2110535125695f859b037a21b41f89287214e074c06e80930b3a045490283c704aa22f40f389ab13660e0c17a90990c4609fc05180b5136215b43d68494917b14ec48b47ada55e1eb2459c6a723124ab214dc65305363562436c8b326be4a3406192bf10da07ac53a8a530d4e4ab41ae880d101e1de43b49285072a0a5a436d2bf11664d7c94680c3117a24d449c836f057a1a9c956886d101a1e2c3bc87f107164a1245ed28d01864a1c1e892bf12fe25a435392ad06ba0844406880f0ef21da494283950542194c4c6441388263ed2459d2bf0b361fd41f581d302a20f1c45e8409069624d449c86a711664ab245ec1e7134e26ac35388bd255922ce10888b287ef23041c986250792191437383f7118a437490b86df050d23164628945146629749c18cf2918b189494b88c187261bec312488f8b2a4c8242cc213112a02ac156482b858a2cc2374ca1717962872312c9450dd218944678a8c8c4b1ba41c98625128a2164415926f0df212f405e8717110b1ad49c18ea690b31894949839290572a340f289b68dd3189425e8625128a0e4c9498717017a1be47314655918230e2312cab7128a21643124649910a0aba312c6250a7212e454c463ba1b2) (ReplayFast.packedGroup 6 0x1d6c3dd46dd815e04241f4825508b61b7490292bf21361e1499b819f0f77199c5d94785a31a01541948488868b085c1a246dd815e042422d83e904aa0f1c90286dd0cae0bd462c8bed0f0a44aa39bc667002d1b7608480af04aa026432b866d198d195e1c192048bc7002c483441184aa0f1c208448987d209541e383b50cbe25aa22dc04b0bc60b5e3118cd884070b5c10b882682b71a1457c4109815e0f1c24a845b02b61fd437d866d0cde12e48f290d322c2171403a847b08ea2174204882307a2028c08484cf26ea4e9434f85130a32153404092ee82132f0c48987cd0fa242743998109057e1cdc2c38825248e2cf20adc0af078e19b44b5815b01ce4c1c88c81bd0b360fac231886d185a10220adc45b097219bc05786fb078e125404c820307ce426c204848902b646ac19a8518891317148b0847b08ea00ec40c92330a321a7c36e84892782195a101d0d3092a02bc37d845b09720264337866d0b8a458423d8475237600ec99985190d3e1eec10186dd0912195c0c1816310fe208a454c2f504fd173626785cc8bb7176c880473d8756048c2e4445b815e0f1c2ce845b01ce4c1c88c859b07d6132c3238cc312fd118e1f587f5257e0e0c204445b815e125422d80950fea1bec231873c90bb00ec1bd832f0f77082c3a9c5b121d91cf63a985390e791d4e38a843510c9116e05784950b3a02646d584cb09421bec33786670b8a056c22d93990e7a0afc38a8f6f1d5e3da42558ae88e7b2d344128acc8e6f2b3c9248ac88e4b17dc9b18282868b1abc1a244d589aa1aca38ec03d007213c2383c06300ce49e2231c56f08c51b7667986cf8a76236a345d1b1247a0d121d6c3ad0e5105de0bb88a88caf27342c4859f0f9a428438e4411a1f6104414040198032002c98384168c9348641424617a52e02ba00dc6cf003625aa21fc03d087d17ae7708512833f09541e3928121f5061e0c38dc3033e374a08dc1bf0235179e2b7856d141d149e0648aee8a07031406489ca89c336841188d9689630a142f3827e891315bc2b68b5489070f04548431fa1e21b72057c0af1276140c2678483015e0c7c1e584950962191c24484e104aa437414084a1277e0c0c88844898962122428144b189060c7c28187c9015e12549ba85270b0e12c42cf45278a06133c241831f079606f42cd852704aa2fb41f88c59015619243dd90ee8a4f02bc241831f0a061f249ba8495257e149a258ccb9196e1f34850909d255a12c48628a748963294c2588a288a4f161c58085ea8a0702bc2b444e181ce034475f4483863e16744b080af11f202bc24184b9173d120e2418255015e0c7c1e584950b3a4e1c35c870111d6191443f8cd9198e431489783d107e2161c2cf87cd214242744798c391451120e18f859d12c202bc47c80af092a23b421a8a5288971cdc20142a78afe1c92068c0d109c22b92068c0c701922b2a057c31f079612542819395090609544c28cb71972431415386471eea1d3c7cd8281131602bc478816503da3c8400a8de900c2019c0bf93611d7e3e447b180d119bd0a9e18f8483092a261465c8cb7218a140c3db82a711e2112c43f85a111060abc844860d0c2e149c123444b8cae0c7c24a85030906261465c8cb7218a0f2c3db88f102820a9c32486450c464e548958e6304021d6c38383d7089602ec42e868b06120d2c5ab894888973e7c22b8f7508963e443a988568e0f256c1ec93688caf120c4c2831f092a32dc2818cb9218a4e5448142a7930a12542418f75063e2fb465c8cb70cae196438382a71ec61cf432e82311f2d1cf62818483092a261465c831f196e2fb42c380ab218a4e543a780a311e2240c0a0868b09ea109c49c87830f921cf2324c25507961d3c1408cc70ce221fc100864893170f2c86349858a060c7c2ce870117de122a4c0c7cd2142250449a914f126125fe436828492d3050490849058bfe478a325c9050c9525865f7870091e30e147c0836d268d21a629d91e089071254281939509062502038c4cf0a2601c48d744898b3a125418f8d830c8e15f426783cb037a166c43e85670912311c1d2849905091eee05d860d0c1e144a281c31f0a0612542ce8bef21211ede2ce84ca8f632bbc24d8af48a07125432a87b10a060c4a3d8c7bb0caa0c7c24a887d0f6e1b34434856b08061f343eb909d0f261ec2434c43514b51ede9b784030f9e1f5c3fd87930f6d1eee32a831f079612542ce938708064f343e787fb0f7628c46c1849b146e191443488eb19b24314478486985c6288a3ddc655092a4e1c20187cf0ff61f3484e831f079606f43dd825507e22fb462c80ab055a0ac466386230c8a02ec98b821727351eee32a8495270e100c3eb87930f9e1fec3e6909d063e1edc36687b1805e0f2c24a834b0f6210d49d186a714a11ede3db87b98a662ad23dbcc231b121a0452d47b198220fbc43487e08e3b14cc51884b114b51a1e2998a5a8cab14cc55445d58a7214cc54b44638a722a7218fc31f08c624ea257c585090a12ba231c4630baa0c7c24a87b70b0a4e542cf45d5863e2502245c5331285120e3e1893488c724dc18fc463092a0c7c2418a89145220942b684b9150d120e34385850b3606f423185d5099e0c7c24a86550d9a15fc2b3848309722a1c2b6859f0f9a42743da92ad091629d2343c31f1511175618f85698a66)) (q (ReplayFast.packedGroup 6 0x264061866913b6285441686dc82eb07a40ba929710b714ec418417590b614ec00c81e9078e20c41f5859b11d2074c04c840902ea1b8c01383830402232a418c8311345216e29d884583d24afc84d856d106227044e890f30ff242746ac89ca906323144d947d18fa21fe2413c8b7245213c211fc9a5047e26ca24ec2111ce50d6e1ad863486eb0adc85d4291874a1c8a070c0e114ae0a4407081e906ea496c29d8a0e86eb2a7c2128a2c8523038424e80e105224afc2b783e30b0e167c8a187cd0ca642749568b8a85230384148853b13910a46212853b141909de29d89a481c309dc0708019052215b40f485870b3e1f343e787fb06ea0c7429d89ea86eb42749568b0b15fe4bc41f38afd06ea0b3c69992bf157920260538a208c2f14ec4d942778c2e038400c829103d2026406186690a76276c50a8277124d185e07082910c2e07a2367c56d0e2a1f544a046178c2e192e36788c88c2f15b42c487150b3e185c84d864a81c3131c2b680e11012161c1f1859f22861f34329909d0a761b72070c56d257e20242c383e3274a450c2cf869f0ca21f3407088258a7214ec4e340e1a14218c44e781510a3246c407048178f9a1f4684e8d59145d0a463e881e9101215b41f191430ca6161c2cf87cd0df6496c43282911ee9202629d853913c51f462638809003215b42c3859f0fa21ccc40b89a7104a24d496d8a38902f15b42c3859f0f9a427400c80bd1ab2250440b8a4505763a1a412c935014e28e240bc0a71489202637d81e8886315fc21847c38b0a1f8a3ddc53b0a7214cc50445e3800e178a38ac1e10e291ede0f088248cd30f8c404463787be22ca095c3710255068e3348636830f068c0c345ef89f617ba376c1df1a8d198e1e788ea87ef00641fb41f380c207ca22dc0ed08b509f61dd827c882b161c20a465787e22112323c1df10b500c61e580308bcf030c46e4495879e1914376441d877a2a9a1a2c56d1459096612b825909190b8e5008a07063a27620f4c41d05c607a41a28495093b14ec4f244958a7628342f387c289130ae40cb434585c607a41d9853b068a26ca222c3d50889107620e84838a7626c220ec2e303d210742b6848314b216142cf87d70f26269c51c83bb07b2300a241c56d068a29141dd82b92741111615c8de0883b15b417181e9083a0f644d985870b3e1f5c3c9822314d62fbc473441d85c607a41a283b38a76269a1a2c56d0f850b8e29d8a0313c228040f4856d05c50cee1ac92ad212a0a3216dc09303a50a361dd883083d30b6c0f4859d05ca26cc4d889a70b364afc4d5835907aa1a9c4048d590186203440981d10ef21e4c0a8828c85eb009c14242db85b614ec29c84c713fd0b6e00c82db03ce28044f089d9047e280a16dc53b12450b6635389f6834b1a9c2344121932a18ac4b1411b81fa374a07dc6c11ed502be9b2848303490066057801924fe02bc00c811b024203ea14ec25510d904863fa829d04aa0fa43dd40fb815e006408d92dd0df60fa412a80fb078e0b5c090837902e222541a280bb12d6104414083b500aa2f3c19d80490916133c40b4121815e006416b811b0fea4b741f48255078e04848b4933707660ed416d85b10b72095446d8c68824302bc00c811b05ae4b741f48255078e463432f848921f60a04020885c823702bc00c83e904aa0bd414e8827015e006417a864712d60a7405a83e904aa125420e811b248a21f46168bb316b6111433185c48237125405780fb00320bd420e83c704aa191c140896b053a02d437d83e90c7a046c5d987b7055232fc467411b899e06f42cd8121076a0b6408d8bcf0939107612a864712d60a741f4918d00aa198c446920507062f6c61642f5815e006407d849505ae0bd432b92bf083a0fa499b88c9197e08548ba819e8caf1e1490242f5815e006416b83e904aa0f1c32b924505ea21a633682808caf02bc32b801890bb4cd489742d780960b5c3b54463926a10944a04019815e006424a80fb0fea161c9ca89810b3d006605780fb092a118c00c909b0c2f185c464842513061f7c493401988c602bc1f580190b3606f41e3809911d2102466191190b9222a2325c7cf0ff621744768425133a4bc44bb446388c6192c24a80fb015e1cec47988c907ca21a448648f38ade23ea476c97325e2259242ec94f25e2256a3dbc95b125e1f7c4c44463815e0f1c231464b815e1edc07d87f5092a192a3dbc0fb0c791e860a48ef08e4b090c7e24617929a259c3ef891c821344a43d0828081f702bc084927f01f517de124822f202d084e124823b1fcd006e12a82170036084a07dc5f7097203ec2fb8109015e0f1c04a91ff0c8e1c9447640fb8c2e039c084849525e9007607d801c8c2f042430b45f7815e04241e3840f07ce0fac04b84951eea23cc07387b71d7e03cc07b90d31cc6377c2fb885d08fe4582479c109092a3dd405783c7081e0fac0738ebf01e603dc73181ff1bbd135626a851891e3172413f48ed812e0f1c42e8be08dbb4ab44fc44dd87ce2252084c0af021209541f486dd0fea13743dd829c90db0854101818f07691376084886d015e137436e486d815e042422d86dd25ba1fd41f48255078e21b499b9169033e2ecc24482db0b62236e105865f050121b61e392dd04aa0fa489780070ec9209e95f87ba8dbb1b7405781090c8e43ec05a825507d2) (ReplayFast.packedGroup 6 0x4f400a4099813226e43e988e5136207fc38c80bd029e1bfc96592bf047e26ec13f86ff07424944900915887431e244f392ed13b509fe42289290d0209fc78b8ea484ff22cc490423f8b2e1afa0ffc9b1122e0f8c4dd814f0dfe4b2c4da868103fe494493f83c5074107fe48b83e31376053c37f92cb136a1a04073823f0a060f1c2ec8ee522b23b4c1d2869905fa040413f81ff1b810f8e5e49293047d0e8605e884510cd09ee1a98546829f26c437f84cd0aee0fd40a7827b0b4e0fac2cc88b9278e1c642619207017a211445f875507c6494406e9159073a0e8415691b7066a19c430f867c87c70f8c3c4c4ad183e274a1f1c9e707c6276a3aac927103e24922d3c3f5029e09ec37f88790b4e176493f83e701ce1e222d3c87907ea053c13d86ff047e49441e2875507ca169c4de487987ea053c13d86ff1232249c43c85d924fe0f9c48e846d124121e648c83e507ea053c13d82b51235053e37f84cd0aee1e9c37f84cd0aee26ec5e483c92526039c05e8845047e251449391e1123a1a943298e4d029e392a3c4c5030d6a1a9477345038a06279c06389be899b26c426683f504f6148c4da44cd93762f249498879111a26d411f84cd128908fe11f89a6899b2464493891d03760f94242865309991bde34183c1115913362b886a5099a494c37b44938f12124a446c58d0b22284a1f1c3e305691d5688f8754903f110c74c47d383aa26b215ac82d251d07564dc809911ca26c440f85750fa615dc60e8599037a0ad431292bf2596133c4d584c30cda26cc01692490ace202c3fd914d1b12269433f8259214a1a248948109008e0a0c8bc81d4856b0f642ba83bd251e202c3fd914d21e64c5c31189a5056a215412a8cc713510ad615a89a6903f1f4c4dd86f92526130c96580bd108a26cc28d862508861a9474c92691d4d1f4e60e87d3136a126c3fc909d1162189495f89ab249226ca3e9c9bb0b8e30723aac575229a43cc4ea474185860dbc1fd465984a60ae42ca8658892715c424284928cb3194c06588dc863709541e381bd0f0a1374208865f0cb202ea16dc31b10f50ac62cd82da813326e404c82b111a21bfc94b928307ce236c4df89cb1386194c3538f9f2366091a158c099137226c437f8754813326e404c888d135a0ac44d842d38aee13ca158c7d305a60fb43a087d30aea245c1ec83bd04aa26cc2c882c906de436c40f884f0ca2188c4d48cc705611f4e94989ba8e8349044d192931376165445483ed1a3e32fc3c582150b7606643e983cb0e810c662ca83d70d4e0d643a692b30186203440982af0ef21e4c1078319064122a63c189aa911b26c4472888c85a726cc47589aa813326e44d882d313b21324454809885a70b4c4d248eb8b221e0a169c8a907b21324475928f0c4a0b0c1ec8de10f1a1fec8a6892f014e23b416989d091db4afc50a80e913f90b4e169892e91d7202c40987fb0f2645346f082c7125d22a637c8755899222a2226c755089916f626685bc91d30a4c3c548e5899226e246dc9a7084a26ca0cfd18d17664cdc0cf48cf905a4a9241cc575107109f68a780cb0e9609f2465d2fd2591232660c92b291671a9c75348a9908a2772446c9a7136612b448b4889848e1af43608f9285b30f3c16c486d85e62cb23aac7550c0d216e12a83ed11c9216626f8ee89097114c44446078c0e46c41574845922e029c4d2483985720f54425483184b6005240ed0a307760f5441c47e98ef218d23a8c2b717bd1ade2c286b68e230f2c60846dfa6e22a4214fc25b053d00be1b6802e8aa71b3486280310aa635f235bc7910f661f8a32cc217002d12c633684108833036c8a0885081573164055432b8d6a22d202ac851167e156406d83f1037a0154889832b00de196411042f7877a0f6417b87970f1a42743fd84192745120e35b8f1a85b312545f78b2c848b0f0c40e41a580b6120a04cc2451405016e04c805b0dbe006429d81a5134909164918c1f140d06962ce8115179226ec4d98c1f122d016e02d86df0a7615b416c81a50e2216143f187d70f260eec13893470489069616c805b0dbe006429d856d034a275a16cc05b0a7615b425889f707be0b649d244b1813214ec36f801900b61d444d98585179212c23a8c56d11fe275a388c271124d016e95f805a8dbf016c2cd8b3f013119ce01386628b4f307c4e5405b8a76268c02d938500b60b8e29c87e885a719cc50a405b813214ec16982e307ca16242b6859f274a1f3402d86a713550b8e2c4853b09620b4c29d856d07ca162404c859f274a1f343e787d70ff61e4c36f8d1f05c6169c4ef46df87ca16242cf87d70f261f3c3fd93a505b2169c35389fc85a7026429d8bc90b120b4c258c31d13750b4e4d283e90b1209542584131a13a42844e7875102a204c214fc3ed12f90a7649c80a71479097606a80d9002905ce014829c80b70a7c1c3909d21420fb496c89cf0f3e1d4412e81510d3e085c01a82d300b61ca40b946dd8cce0aba258d2d90e210a6696c928a83d30954895876b096200a442c40e187b60a6204cc09914ae02644d880e103d20fac2cd81d302a24afc04c8a79153e356440687790db90a6610882988dbb0d7c353863481c3038404c89b081c3026407081dd145902661d981e90132496c42d41758df60f243738645050a1b7c140409982ea07a429d88451062))) (q (q (ReplayFast.packedGroup 6 0x4ac02682f3079e04741d28285015a024c97584b4823b00040de804d0dca095c09482b104c102960268001037a04ac094818b079e1b341408283060a0964058811d0ace166c130405782520134000818b18ba04ac52f803515020e1432283cf092a12942a6820100ae0c241d183ab05a20a1437180ad03ae105c664811f025a0af47f9405782560134094818b000231745f78035070a19142528201092a153454083cf028e455c009821b00ae0e941428cc91e5602940c981d1021637ca052c129031631747ab4057809a12542a681d3000100d600081bd025604a40c5804d079e1b3416783ef1822343c12b8057006a029410088a3028a3a84306833e814b04ac00083ef009a0f3c3668c1104ae191414180b1028a04340e740578d9a0f3c608825707de0b3c5f78645092a153c2a680a5040205140eb80d70e7a0bec02b833e814b0a0c92e80b122ae074a000c00105220132000ca35025200040c582e50b990006095804d0002426c05240018d9a000486280d903310296094818b05ca029451a412b82560a4c53886fb009a1b9c39d81290316497c0a483510252013439d929f15021a9c0ba8f088527013409583e70df64a0a130c18b0ae104ae026812b0252062c16c8a8105260b941308a708527198c143804105b209540de80db07e22174377412b951e04ac538424d8316433a095c04d0252093462d83b914be04ac2bf84950cfe2a0455686a703223562095c129049a297c1b183b915022acc166812b05261dba126ca8f02520b6c9ed92bf04990b6e5388a5f07b204a42a382228253130402683cf10c20134472812903fe28d402682db0252154c33180a317de131c54086a70f3e2a945598aad09262a6a17ac1b705fe06c216dc04d11ca04a414381fb05b2303c0ff82db0afe2a3c02684950cfe0d045718af315b6164417a4341950229c42ca804d092a19fc17ac3b90d4e4bec40392b285b70134472812903fe0b64607828703f62a3c51a8a71077216545408ab30d4e0b34342932925650b6600080d90ce6066442d4129951e04a455242a18afe0b62148c6fb012e05d61488174851b4a340f686e2849b14bc55b41cd87ca094c32980cb0e1a0b6c150404d89820132052ca5f084a2ab2026ca4b014a013439686fb2582073404c412d8a5e2ec2026ca8f009a062c146812d195e093407585a714bd09361dd824c825b0eec95f8ab706e204b2146c28d151d0b568c981ae851b0a340c5804c851b1f4c14682e521810a3614682e5014a0b3c1e68a5f07da31741a08215042e0b0c7b28c9f0fce45dc12380350d7a3dc2146c7d30a8e0ae41dd83710fe1098e298826284cb181c8914263817e017c6a8420d81aa18fa0abc2d502724a62052c0a502ae496c37d83c924a247945388a81146a223c52f4157814a13040c58a8f009b013455240a582ae496c1068ac5014a2c6458893b7013207c408b420d841a055c9db83c90df6496c53883df01320efc92886a714be094c30f8a3484c3045c51a420d814a2a020abca4b14e22a3c10680a515020b3465789b904c2055c1f18a5e84c30efc474828c841b2a3c05282e5195e0e047b2820d18ca4cac1df8a81059a1df42fc420d84c609941308e5b1ef608347a241d5898e46c2052c7c1151e292c05282f518ba0e1c17280db0b7a1e7453840a585ea075405280db0fc20b0c7f040a5870e31741dd83d9014a28d20eac4c103a90d06378834114690bd650282f505ca4afc54786f114be292c55b82b926850bd654786f105ea4afc31386210c510bd652f83a105ea2b6a1d0c3a10a0518a659c86bb16b9189e58886bb166118861ec83fd0f1642749478815257e2f1a30fc2cd03761e0440d45bda34248c4089435186a216f22fac1910de5140e2818ac48bcf1ad478982468b9b1f7c54045bd86d62d8a2b8c52f0dd112a61aa823e88370f4c0ed85f487c703ac55b43a194be0e8451a43498fee4b4425440cd8d3e0332198c62121c2085c20d91b0854b0ed415283488597475c1a44129809a04a416542f5884a2de2165c099079e19145388a5f17de2acc1658a3506624a3494381ed01ae0e9417a43318a462ada165c3d5117a2ab213ac68d251904a652f836507720af42a387f0809b292c04c83e3009a0eec0948ccb146a1684126cab7025b0b0c9a1412995020f4c1dd86a70251013604c83e30a0a4cac37883d9149628d42ca804d14e2052c5598571025a2adc2de8485155904b6066869f0253179c3cf40a58f520ff2026c505146a222c52586f107b20fb416e83650c3e2adc0b882c303fa1d043c5878d0f1e428484e875f0ee21d743cf869f0d461a840268ab30afe133c41385190d7a1b041758fc11f7a049471985cc809b07f4188868505d61eac173812d025202941ca82cb04ea0d243148627041e1fb4198824d0e7e1c3c60b804d10f5187e161863887c70f8c52f45e7a12a1d02218c01500be10c21f1c3e31496332c2d3c28d0a8f1e2c84e8d591559140e2128b28899b0fbc31643e381320f8c52582b904a613345388a35059e0ddc0b4929d07de0d0c061884d1559133615c8a35257e13321f1c3e31495133631c8ab687c7196455643a1955a0d9440e914e84ff42dc94e85830bcd07fe12a81fe82cb02b4013816500fe06da11fc3d90f3504c641d813083ff14141f88418829f01fc00a4137826e) (ReplayFast.packedGroup 6 0x6949db83f70ade109455743f78b1233ac85087cd0806185a13bc0cb060a04a413b83f707fe28b4222c4bb086b14e43b6441d828212221ffca2d06f64eac267857d028225a485c81b30e3a05bc048414f810a053a1fbc8df09c20ece2c388170b3d09de0d284c10252167409983050252192a065c277060a04a406583b31466078c2b6844b15550ece13b8a8c819709dc0658aa285b3109454f427784ee10d40f1830501960ffc1d982d907ee078c2b6844b0a72131c54a42d983c615b422582d905ee2caa16cc83905b10ece0f1856d08960eca1ffc277086a078c18280cb092a11141fb83e103c610741ff90a109490ffe3c582bd07fd12960f1914f098e14e45da4445883a078c18283e1088a42848a78a9e888b1e2c2228797164d12560d282a703c61094471443584ee032c1828a89118a2a1a13bc12904ee167417193dc84ef032c0948277092a10d44af82f6892b28dc21ac1a5054e4eaa13bc1291451032e06584c10c49073612982b72599065e0dd8d591016203c40887690e960732065c129019613049a940cb886a065c18284bf092a09dc06584a504fb05046b6427784ee453c30b40cb87c209f428184cf0afa05044b484f30cfe032c2958979057214e458f452b8a722eda065c0cb10ad140e281914f0ca9140e9b283e121421e2c22287970a662cba13ec1bb0ade2abc541827d149909de850878b088a09da25fc12d094b109432a4435832e0c1428184a5097e25a431d8434897f0c1421284be8a0704b4252c533084a2e9a21ac44b0a722e720cbc305025228cc2ce84351452065c1728a3709c21294267814108a219fc3e88d88894b28c43e8849a832f12945148435096a25a424a84e107aa4d944328197057214e456044e18ade28da25ac4b91049129621a8a29098200649a58ac70f1a1e443fd87b3269a230c3d8449589820fda21ac6430e564eaa200c08500290ece32a82a70c2d0c1609e8a4e85f71edc52c413d876604a417d813d06f610042998a5b0282173c9c4413d87660bec1bd83c5027a15bc0948a230b1210d434381410926479487183a307a20c1418482f3040219fc0f681650366208c0a886230daa071a249c37b02820f1487183a30913464c85c443583a204a41d9813d14721a1c51185890da60c7452b8529072625a49c442fb82520bec09e856f05ee294a200ca2303c224d21a4c0c71d6d0bee51181e314a504f61d98a6105f60a9c3434129827a04a41a48a4f0d1e294a1a4c13d0765051e2dc8d7a827b10040a387f5027a0d220a3c13d028e26a42958a6e828f051c20bc4c10349100609e812914c9051e0a3840085a300642948944828f0b4400c8147027a04a453283eb078e4a5c460840923ca229442086a5057e3ff41088a6285a30b44200c13d126d0b4609e8a3b164629aa0a3c13d028e14ec48f41478742051c1688a6a874326a40f38936828f051c48f42938ff6188c8b2413d82520a4c1d0868f027a14a429c84c717410f8e35288c687430a4c094868f074200649bc43a1927628fc1a8cb2315110a4e149853b051a00644d28917164626ca1a0c52b07250cfe9238a7a85a3079c21a412985a2293c1688129068229ac260833f069314a4537434185a214ec4d4433fa51a29a4061866885a304a416883b3027a0bee2948a5c85e71ad4450824685a30b44094428d8a760a3216dc53b23290b669ba936507aa2abc2448a4c85a30a4c158813d05b20b6c1688bef05d314a42998ab085a31ad41fa859d0e020b4435382bd209d0b6e2948a4885b30cec168c52914fd0ac61f782cf06ee18b2149c4c1052314ec0d2828d8a5226da130c815155105162d5882d154504f6146813d051a05ac04281b0825304a40a2896503d60f6413085b303a22bf2130c129028a0fd43c5909d11264e8c95685330c4a1a7c59a851d166d05160948935025207ac0a281d1076628e40f582c714b203a41388a510ad6052c52d4145825207ac0958a60825304a449b81290289051e21a89f0828b07ac21a8a6a8253051c094814507ea096600c81d6828b09644a081451265096631e892b025a06920a3c1eb028e074629483f6828f04a40a381d107ea0a9c0ebc5290c4907460f584350ca9064e01b919a828f04a40c9853b03d6051c3958623134a1d8c4d84193825a051e16081eb0326051c3eb8793088a10041b889a4832715ac29d89b4828f07ac20188e6825b0f343488c80825304a40968147126605d600c85290725051e4a083f526be051612982b90b0a194c19d88dd264e24e2096c949272a0bda095c56f05ed04a61fa859d0e0207ac95d40bf8226130405f411f87c24a22058c2cd077e1e34058877125f50476270822f049239d2058c78b0f1a1df43fd86d6815b02140d6889c814b4b449068670812746841a4406f8016001c0c4405789da06c2026cca917ba090c64b4035808e10ea000c4c1009a0f3c366812b000206f401a825502b2036c1f886ef18b2174c1558ce70162009c304806f05d21524436854d274d00d6000925b009a0004095812903160f3c01a87c90c8a1b9c3ed82f30a9e153402b80a504c204741d28285015a024c09184b4823b06f4372811d04ae024a08ec1230dc6075a052d08322ae4dfc1404057816230d201ac12903160134095864517de00d41c280570dc20bcc05282012106000409482610b36)) (q (ReplayFast.packedGroup 6 0x9c2098c9370d7624ea095c6d1027206ca069c5290256034c26080c101ae29fc28281308257034c0958307025104c6524814514b904ae29480d30982030406b8019167e21442c1815102560914587412b848a03345b940d38982030406b81af0a5204ac13e826101a604c213ec50504c32e6492d8b828257130406080d70a5206bc1fa8a7f253a14140618a49155604ac52e40d3a53a1b2c0b4837901a6055c20082ee835f030406b8529003209f455c81af24b62a3206bd28d01ae034c02f8260835f06bc52e427d81d621445378151048909860b585a9034909161a982cd0c6d06be19d8a48834b133c13a413d877204f2065c99d12e619a44cb40c18a6606bc0658a4712860ba43fa8a8b07b216cc3c58791213a1ed43d993a30d3e06940b583f101822aa406184030a8607c6470870a83bb24cc4a088151269075e1bc88d8835f06bc29980cb148e296c0eb8a7d0bde2ac43fa82611515075e29981af14b64a740618aa90cd2130455041af8a66032c2d0850514fa17bc55841a594b62c8c554414b927628fc1a88a52824725245308b23155d032e29980cb1542048c94685a10186296c3348aa8827b0d3411f4131a53a4afc0618ba3169219a45d4412b84a6194c334827f05722a1a065c4c10a66250c06587f5024714a4558411f91a62522037ca9103d6252200cc019023e01bc9af8122823f1304148806f80de130403782dd023e04a459f85590a9a155406d816707e24a1c0de82e9028242e427982f105f20ed412d82630225047e09182e300dd032e0f58a8a80df006409182dd26a604a41f8928703ad016e1dd8740805706bc8dc865700760c2a00cc06f051a0b74037802b0196048c03780190a52016a00cc01900de12d40d2406f878a0b741bd813125ba04ac369837b078a006487191e5074601bc08f4131a2de04a2095c68f0032237c51b40cd905a491a00cc01905ba00ac2ce81c3024617040f1812b15220f0c17280cd10161fec36f92570aa24db4545867f186610d2066d2a5177e1e7c53a80cd15190066095812303ba16240e1859d003226ec9c281f1213626ac923880b0ff6453422289b080330f1409581c305ba16741bd8131027a006487191e50746052c037824514f901be16e801909f6050416a806f1b9909162368aa882970b7428f801882630dec1228096825704ac09181c30b3a0b9409882a726ed04c6095812303c615a2095c8df0525048e16e802b02560cfc091813114420eec0a584e105ee28da0a5c2930296120c513413182560a4c09192dd145104ae098827d02560a4c1bb82c31ac504ae098827d061a04ac1dd848315050c36098827d07760a4c19f858902820f3434887c90e56197c1eb8c9309ea0d2c45b88bb26ba0c343c583a32142233213ec13105260cfc13e83e105ee293213ec7c90e56052c32f8319147904c6149833f25ba04c413e937882630a4c19f92dd0b1205049bc81310e6a48443f18a86826304c43e6433f8766048c9d5840d077616241ff83cd0d9a0a4c29985b50906424c53e815106ee05b419f440d87fe0a4c2068568867f0cfc0da43ffa6de0a4c3dc92dd05ee15a21fbc93b07ae243a19fc2cf06ee0cfa1f0c56f14990cfe0b6919285b71a04545429f90123eb45614245a48a1c02110c4f9048a08820b6c2cf02da04dc0e0829e82470a4c09182db02cf21440b381610a0a036c1f8808502c90b6e091829310a214141f88b3f0a9a155406d91410226096c26084c704c61752091c3f105260b6c16781690aca0ddc0b69197042e4a1c85b929d0aaa037409b81af02461b4401d91b906150b6e16d83f105264a1c195c32b0c490b6e1f890e305270a4429d8539097226ba13bc8b50725091630685188433212c22985210859084e1f89141039d082610482130431082682187251c19081663085f7263e410a0e3c209061902ae1f881bd04aa2fb41e580ab08550596418912e811b0194046414389aa1452065c1a50eb60b6c059c4cf028500ae2948019860a04a406583c5003200ac0b2805b11be438c1c983a5016628cc55188c51555059602d88df213628cc5248ab914fe0f0c0cb8aaa80b728cc0ee89b680570064094830514661094555401981960c14015848f00b60dec0b280190b124184462833f14f62034353877906ba0844299832507ee2aa200cc1290032123c02d837b0a6628c429c81410b9e1db200cc305025200620b2c0cb0056123c02d837b03da15b41e28305025209142c483e104ee237c204844b074608141ff81412172173c0d98309010a054433f8165038e208c3a282930a550ffe2b6844b0ca90fde0a08c06840b123c02d837b078a10241d1906111be107410283b38a66291a102c56d0896094c557914d07861fe4102853314f909de09483050d9e09162b683b2823f288451b8a31048a289a00cc2770032047a13bc48f11be016a08fc93114424bb451b402b81960c14094827707ee0dec01581e107fe24fc8308a79254a20443a58a9f0a72047c3b6815111310ffe0f0837b078a0ffc87184bb07460e94059841d0ba90ffe9db83c5003224cc4a483c31282065c46b402b860a09dc01584c105b100ae1fb830504ee032c2c4846319d61d2c4088d590f3e0cfc34f802a87ef09dc20b81a501960c1400c93b707ee07740f0891b125e0f0c4938197213624821fbc30508c6) (q (ReplayFast.packedGroup 6 0x7f402d411f8032340a057c0191e2501be5d5801983ba01bc09f8af7003101be09f801903d602bc168806e8033055c0e881dd0da604fc08f83a102ea006208fc13f270a0b7408f813f270a1b4c2948307043d047e09f81e70da6047c95f8340843f09fc4d5411f823e24da0e8c06f02ae02bc369817482af04fc0e880ed03ce087c4dd8a9102ae091210fc1d1027e167410f86eb24b6451a10fc06f043e034e37d80d2843f01bc0e880ed04b107460e881dd129107460e886fb0a76077448b806f01a7237c06941d183ba24ea0b9c3cb182205a41bb85650fca087a09fc1d10525006e1e3801b240904ae09f812a817709541f6889521de085c0b980bb0501074603780af03a10a363a58811251d09c61388954833f09540cf40d3a5060e94069427fa57e0e4a13ec6a5270509c62938ad0845b0ee41b082c907f108561dc83610f49080e1f591a68403094c38641dd852602be263806f098202bc0ee8539152a28ac3b68a9307ca1f0c2b687cd274a347c0ffc6a714ed07c61bb803083bb14e40ee40af80de13042c380af03fe14e452a8a95152619a499080c3253a29da0f0c3b9057a4ac20eeca55152a28ac3b687d5152505b61bb816c839b085410141af87b60732017c1e5005d068e10085e2829719740d141458f76282a09cc505056104a60de86ee824b0c1459c41238b2a16d2069c3cf25fd032e0df88f4815f07fc094406f819601bc06981391442162409180af149a04940a54139819601bc06981391442048c0a285890297167c3e787fb21e609f20a2c0cb015e293209cc4c700de10d2092c2711441048e2b68a42815f032c0918a45015e032c0698a43118a2f2451c412380de032c51040d38196006451d80d3149a048c97888030f66230c5224123819601bc5108271097614e452040d3a76e02ba065c0cb015e01bc00c81af0246034c2b78589024a04e418e887303b904e62c4831d127d04962b786d303c208b40a2811f0d061bdc3ff837907261dcc0c0812505d5034e25c80d2824706bc06580af00de006409c814b14e60914091414b815e06bc065801903e209fc5e4814b0ada1c5417d427f8df60f2449b8463077e0fa412891ff127107c60f08bc9127e25044628934827306bc06580af00de00649db8245276e29cc091c3bf12922abc0918ca30a520fa412890a107262a0c3e68138835f131c069413982e204e20a2d0f3126d034e05781f100de006429c876d14ce07f41b48145153a1a0c97887ff0ee601140698f4506f229da0a2c3c90df63d4a065c1af028a01bc06584b9146e24c45178c1f1459032e0a280af03e201bc9db8fc9017a1bec065857f0792006496281fd1ce109f600c8a3a84e3078449941f18a6602bc0378019146207c40f0827126de29b455a8675155109c69db93870df60f240f083e5274a1a9c8ff8a7c83e307c42454261853a29e2122ca3703c22522116ca2503c224da0f8c4c70ba9078e53683af24ad07762c481e10e2a1742069c3bf03fa034a02dc2e7071e016a0e4c2c3278904e61f280c71872100c3a687490a861a7c38981f081a70d3c97d40af815e01bc069824504e102be11681dd015e078c2c480c307ae072485087cd0f16006409c87c30e1104e600c924b14d102be057822d00de006409c40af80de28841dd822d145a006451281dd018628bc161836507b20fec31c878b015e42743da93a3255a12bc34f8a2708821fca116c1dd018601bc00c84c126a608b42c483d7039242843c5826107761d5c45d8365126d09869258a3a83bb077403780d304c209c649d8a2915122a1c2b687b684c3034c0ee806f26a60064130827104fa2a7c4378a4484fb1bb43db90a10ada1e2c9648a6884e32504499893f0f861f5c3c983f684c324c4510834504e107760ee824589721cd20eec06f01a64d4c00c858703ba24cc5108a3b148a0ee42da8ca283bb01bc0699353045a07743ab87910e961bb425c853915290776069806f26a608b41dd858700324e540ee89370a66250c098862511960bdc1b292c9099e24e44a490db0f161fac0b88651082a143c198422d80de12e447b40d381a6131c39a414b85b2295a069c4c701a504e65128a2d145e1adc96440d38982052c0d7871f02721624069859e8273006409c41af80de23da0a5c1e3028b01bc26388f6827314e453341218d76299a069c3d711dd032e00c8a24818305340df84ea815f28cc0f18a8c813f03740bf406f81a614a40a2806f0fea02f44a2839311821c5c1e491ff110901be060852901a618942cd816b235e051404f80af01964dd434f85870032167c23487cf0ff628fc09c92f100dd032e057852901a618940f585a1029502be0a280c10a52034c312809f26ea0064057859b02d646bc34f84cf0a2a11042c3928d01864a1c2d083d101961bcc405880f0ff61c4c36d81210966194c257896c813f030429480d30c4a027c0a2c14501a6055e1f585290fea23048838392828b030406985290c4a4a3426784b90d19007e267859b02d614548d7860b037a1b348968487003e454c9df868d064e27a41cc8580813f166c0b591af099e14540de86cd0afe14240a287e102ae1a34036809f086105162cd816b235e06f426785150afe1b34284860b0d6616fc246809f251904e609c8b6516ce307c5b6413983d60b1c138822d0ada2dda037ca9100de) (ReplayFast.packedGroup 6 0x10e401e81b483cb000417341c18382403c1148fd88383090c11b8faa837f13f427f8f38833b15cc381418f86ee211a06bc0d7048905fe1ec88c882ab15ec3fe41278662110c21540f58a1a23542b3400d82460d3c0068a210b32049c51f86bf149a0f049e3815101ea2694341852f14924afc51e83df0d4e225c0c886f3260a1dda093c3d901ea2694091834f001a28842cc862f097a2934521857521e61fe4402909d0f264a3c1118a4903ca4afc4998a3d248209ec51c40f582460d3c0068a2124de28f407a85a11472049c52684bd148615d413d4127801a28842e3834e81eb2924091800d14420d3c9378a3d059a0b742cc80f5246a05449e381d3147e0fc41228639271e24ca091c34f024e05fc5268a450b22048c51f800d144205549c7818f14924afc2d08a3d134a07943c1418f801a28841a78599024605549c783f103a6054442a80c3148a28fc1ec928f0d4a203440787bd0e26130c0ce4155869e055425e8a4282ab05fc526834f001a28842ba8155148e130c520853d134a06942968a4882ff05fc37c834e82ff0d3c0938123147e0d3c0068a210b3229142c8817f03ca269493793b3147a291c35392b310161fec24d8a4d0af616920bfca450b22048c51f83d9001a28841a7817f149a4d943c18a3d24de26941b883fd21aa1e2c523909d256e4acc524869f0a3905fe1a78a3b0f9205fa0aac123147e0f640068a2111621a0452485d706b24afc51e4123801a288451d81bf14920fac29790e31349040e37f92ca81eb0034510834f06d60d4c4d2926f1479003607a8a4707ca07bc499800d069e070437c8a3f149a077c2f6849b0c9e435451e87f9084228e207ac155031e292407a81ef12664d940ef8123020503d6267834f0b2e03d44d281ef1266003437e82a7147e28ec0ef82f8831f0f9494788110e960554081c1ef046224ca006c00d1476070451f834f073e13244a8828d126500360e08a3f07ae03d44d281c3069e003425e8a43073e1324499818f0aee130c3e48141099e21ac5208a4d09e219fc3498a450aea25e421d8593018e040c07e9337007a37020bfc4c302fe291a1cfc1c1147e0d3c0ef8126801b00341a7428d8f164284118c6ed148905560e08a3e81eb055452381c1147e076c1eb834f06e203d49b2880107fa240452440f583160d3c37c80f482ab070451f81db03160f5c1a781550b2e0dc486a862f149905564d28525149103d61a789a502aa292496580f483df13241a74155838228fc1eb828d02a907061a781bf001b292426184c9148212f452289331486031c0068713101e2efa0dfc34f0dfe4b2c0c7419d8a0e29020c7ca47069e130c0bfc535148104be1bd9158824f132449940f5948e14dc4d240ef869e033e0fe827e810f03d46ed8e6101de3ae2025c1d923790056067804b0c4600541d881bf073e0fa404382d70ed60a0405a81f3031e1c1403586650461021e0e081bd01c600541cf806b00c24cf4097852b037a04cc64f822f193501360ce84cd000e063a00ac17f06f200541d881bd07d214c41568c6900d613e40938603031e021c613804303de1db4026453187d20e7c621452b8dfe49420bfc3e9073e102200ac39f07d2102400a80cf81b20434043401586f606fc0e0817f019e005403584cd833a4764118cbd117f22f941188be8863b271424181db06390b3e1e38d5c85531c0434c84e11f450a8e29383ae82f30454002413786de0a72015c2cf099a15940b490b7253a4afc38d81790aaa0374154860d05464d6c09b802a8a531bac002452786e20a72290c6b50e0202bc79f451f861a084422540ad835602b223ec3bd254510f623e803d0879145623287c521f211b200cc019253d000600c80008133006404c450f803220aa282c0190bcd140e00c889089d7006460744e180322df226ac019265512fe00c8cae896b00644fd400580320012259c01918a112be00c8c64894b00644c34495803225c2245c0191611122600c8ad4890700644c9446d803214fa234c0191681118e00c8b6288a700645c7444b80322e12222c019173510d600c8a18886300645ca442d80322eb2215c019156d107600c8bb0882f006451a441580322b6a206c01915cd100e00c8ba48803006458843ff80322dd21fbc01912f50f8600c89f487a300645b543b380322dfa1d7c01913710e8600c8b1886cb0064592435180322c6a1a7c01914950d1600c8a9a86830064552433f80322aca19dc019128d0cc600c8aac864f00645c9431d803224b218cc01913410c5600c8b52861b00645a5430780322bca182c01916f10bee00c8b5085f320dc4a842f783a645ea178c2f1047a090c5f542f197f608ec68842ef90fe3102130c0ed04c1046e7b2811b1cb50bae1cc831485d3006454042e780322aea171c0ed09950b7e00c8a5e85b3006452f8a81157609ec53842d585be09ac1378e6885a3091414ec019151d07866ac909503c1091612284c904fe006455b83d9251e202c3fd801915760a4e87982918982320a13fc01914e1096668f878a848b00642648000843f24243d181df02b7056c56b868115b9056e341815a83d7006458d82c51325079e00c8c5116962e1442f8baa83bb00644b889591b5a266a0e8c6970c822cb20bac6b502af1c0471b8101209d04fe2cc883481630f4c1e083fb0bae1514058405b86ca))))) (q (q (q (ReplayFast.packedGroup 6 0x82a12bc14f0e6e081a0a7d3b9003e1304641800105b102b60a784d70159081e1e3925105be0f1c8ff82e9012e0dec94b827f111e105a0c8c2e9067600140c881370092007c103868307a248bc182420783220cec00f86d30e02095c00282070e0214141548fa30b3605ac98a91ae84af04dc19d8005122106461038191067508763fa85048323001413f82d707be087428287f506620ebc2c886f303221a0c00f421d800a09fc1e0801e840f0cec002841705d209fc16b83e511960b341a9879f0e9a0a7440680c50ef20b7c19083e904a2083c1df8cbf001907be0c58eb11d663adc0d682311d5100c60c582e503de09fc14e836d082e00c400682c31ec900c614e836d194a001419d800105ce0ef47b282bd05be00c41d482e883df0a7420b83d703160b940f7829d00020b9c148872683df0cec116878b2142045e376833081df0fa420c40e9853a0ba419883bd0fb10106174821105bd007e07483af05ce045c00f80ef01a601020f3c2bf05bd010608b82230081012613f83b90539010608b82e7003e079c27580ed01de191402082830cc6081c024821d06fe4094810849103dd01062758645079e21fc9798041050e0a0410d825725360dfc457404189d61914024804104f2206410582a10b6216b40a686b306fe3bf48149021204e138c167420786fe39ea077c1e701da03bc0f5824d017a07740068bcd24624834103933081df00340f381dd01da02f437d83c926360b140778e66849b0ffc022840083cf237c00280ed05d220cc0f386450d4e0a5c259824c852f09546638212849b0b7c10887430661079e00282e901da07ac05e81dd03ce189435586b51d09079e07681eb10660ba42d0928d05be4b7c24e401f85ce4edc08b801f1066001427581e721b20dfc282824d24be0b5c123424da1b2001407684cf049a0a1c07380c91d61093602490832221079e08b82e7003e03b49db8833000a13ac1bf81eb1ec904b603d8e16803f03b49db812d04fe0ba412682c90662007c19f85230c4a16840f082de803f03b49db801f027a1892096d3b701da04b417481370d4e0cfc14b81e70b42148c312429787be1a9c07682c906621644379880f1026148c3b487930c4a0fec94685a1071a030c14b82de85af1a9c17442cf8d4e10c2126d3b70539047e34f80af02d61462064c11f0912032418341dd81da07720fdc0ed017a077472d414b84aa0fa41e381fb050244ac167814b25e621fc16b912f02220bc41da89071051049617582aa822f049417340e985ce04941768117053a062c3758005049a118c0748304849b062c375800506c60932176c11704470b2414e41eb859207aa0f2c0bd1cb2077613d836b06c9076e2cd8422822f045c17341d9800a0cea08bc11724b6105a092c0010675045e0c581c303b607940ec813303ba165408b84a507ee140c3a34117979207749db8223022e1a9c0928dad0609088e229846918ae1d243899311064d07765e481c3000a140c0ee41d9888a079418c81d9000a0bb20edc22300022a440ed87df08890bb608b83b284470cb4111844b0316070c18e84a5000a118c1b189108447070c0c582ed063e0c74196844b094a12bc002846304461e2c85086ed064d0cb60c581c3063a1f7a18fc0010e020bb637d82e685ab022c224832e85970eac8b642a58dd642dc41942378c0e1122056c07f015907e635288aa83ab448489141998b6239e2053c4c9014d05660a391b8814f426c13f84c1068207940ac9312806700cc1f480a7247607520acc0330d3e0fa40cc839d03aa1fe484e815883ab214419e883c83331fe484e80330d3e0fa420480a702b31e7c20b414986d20dcc1f040338992000401982e6814f036c90580a7066a0e740fc866724a10366102920d046e0bb4112832c814f0fb406d920b066a20f2019c4c90065016e0a391a48067056401984c107da0cc42c8909b04fe4a0c00681fd0d060f041bc834b0682320c315914d063e1fe41c790a1213a0ad437a842b0ca2172c05384170186016c0e5403382b20a94019815110a20de484d841700b70ebc13f819506e218c2019c15101b20564428909b0186016c13f8417038a0cc40cc800d0b7a07f40198f4d095607547a3401982921a6400c8eee854b056416a82cb0186056484d827f06620e4406c82a5033306643c242a582b2030c02d8329080e426c1f6800d0b7a07f443a8c71054a3c9c25581d51e490e4619a86dc85ab0de42e5842b0a5e0eba06cc15906f2426c96b80d900b50b2e84d839082b3426c1f682cb012e45bc1cd839d07920d0c0ac924f02a2030c16a84c9072309fc20b887b06e31d14149c7fb05250b5637f82e68597199c04b427385aa470a019c3ed080e0ca419b8033192e0a92053c2af014a3fb476284ab03aa3f7a02dc3ed0595011613f805b01da0a74163848f04be02f40538685008a0cfa02dc29d077e09cc3b0875f0ee61e3402d427383fa0efc053875104e60b7a022c1fd04be0112139c0ed026e0a740fe82c7077e123c12f80bd014e09cc1c88371045a1e343b887ab0d0a0cfc022c0451ccd0dc616380ed1066168431c862486d70cec0538340862b152c023c689008e429217cc6a714f90a9e8f885a4851b100c160831484f7029c006423788263ffa118c4df0a2908a62598483057a12520f7c403062a323c22941b5a28a) (ReplayFast.packedGroup 6 0x110c81c81011c4d03ae22b81450afa03ac22b86d3024e0512077c11308ae00cc1f8812d01de048c35a412d80660fc422681238b364ce404a411980660cec0bc838081df007c369811300660fc408c870101de0e040d5811f065e148484084ff072503be19d80050dd60cbc077411988ae0464871809482331b4c22b8119028a15f409380eb8da603aa08cc6d3065e03aa089c0db00660fc4089812302324a1c25e833b003e04dc369800b043a0e4c35a80af0662110c81c810101fe389c0c98e96823304640894127899e166c2b08513262a1a72091c11308ae0fc42269287023302fc25e92450291044e06d80df08ae00cc1f884bd0676007c36981130cce19bc33681190e024914902916f073a0754156872109421fdc1398c6907421834353812c8233044c3368667097a036c22b801f0da600cc1f88701240a45bc0c9839d055a4d84139800c822712f4019833b059616847c080970dd503be05786b50e02049c84040db87e2449c01981db01b6189422b844d003e1b4c05786b50e024204221833081b7076c22b844d01b600cc45c833b276e08741c980af0d6a0cc42218edd01f240e206dc1db0066036c9db80eb8a5a0e4a06dc03307e2036c893833a81b70fc406d8381224e14a206dc4bd03b6007c36982ce817f0dcc1b7835d13ed02ae017845d2252082202ad0db053900ce920803300aa059c263814480ab00cc05580eb10a2036c08980ef098e130483e839d005e481c150921c806702ac019805507e2036c853854d0aaa03ac428811902261304077825b017e098c44f40ef815600cc0774119815600cc07580db07e2429c2a6855510a2059c263889f023213cc27885e9098210ea055d24109820b6405582dd01d6000417682e7068210ac0a5812285db490414e42d981d6490416842cf8e0212fc165c0af16650ad613f86bb0539086610c802e854319bc10c429f8da6007c13d833b000a426c08a427b879a1b3413d829f06ee0fbc608929d02d202749aa82cb01c90a7e369801e84f70cec00293dd002e0dec148827a852f005c148cb2306610a1e19d8005051616849ee837b04f50a06214802e84f7491416f42798a7a00ba12bc3df0be9082e2cb90eb0415081e1be8dd283ff446468341f58f1608b20decbd30d8a1af4843415f926e09ec5344155853e24c20a7cda70a023642090ce4509fe38e2081c36d06ce0f42017c345005e2a7437c810314561db41a2802f153a0484542814f25ca26bc0aa8c55153105560908a85068a00bc54e814f25ca102c081876d02a9053e081802f153a0d142bd876d029d0486081876d068a00bc54e857b02be04840a7d243029d057e081876d068a00bc54e857b14ce1aec9218a9882ab4b2c0fa87a08243040c3b6836f1f020d140178a9d0af60f340aa837722060bf433584c9012a0822081c345005e2a742bd87a7068a00bc37c8a9c805f00bc542812114560fac1a2810314ce0f140af4103805e2a141a2812114564f1c0a88103153206f44d7926f0b8629da0dec1030a5e2a62090c1031532070c3b681211a6a29da090c1c30eda040c54c802f150a1b4c5df8c550d4a20444d7874b06f2273c123815102422a5c0db81b3068e050453381590d0605f627f8f8c8243040c2918a9882070d1425e8a93040e24f4081802f150a0d1437f8a2b0eda2a542128c1f14aa49fc5204103805e2a141a287f5135e14dc0818a96805f0fd4103893d024200bc3b6851b257e4a342d08a77152a030c52a82c10f5900be103893d03fe05f40178a77037a28ac09086d321860fc494389af06ae05fc2c88a9483ff095c52a417d83fe00be0de8a2b040e24f436990c3068a49bc4d78a950b220db4017817f0f1a1a7c3fd817c84af221c54a417d868a06f4515812102fa1a5424d8a96837b081c49e82c9040e1dd43c590a103790486103893d0da6430c54c825707b2163413c81211456191c69a8a5514ee0fb412a92d910c504860908a9304f200b454c858d04ae081c49e8a95095a295412a86bb0f06299c3888a76824309e454c8257040e24f454a888714aa21f409042799532095c103893d001a0b1c352877e84af0fd4103851b068a1db42cc90b714ee1b4c861835907ea146c1a2876d0b3242dc53b893d059208fa105c28900e247da103c4c9068906f649e86ed1529068e21d93cf0871053e35a927b048d008e85a85e900461394243843a82970f6415a40c98d7234f200bc0ed069e002c099401586d20eca005c3c723ca002c0a58015040e005c12a8213097212c200bc2e9029621043fa83eb05be005419d83c7057e084420488a5002d002e1e391e50296081c00a87f501920ba419d800b05160afc10888410d6a005e0578ffc80170fac01688c1037a0f1c0a7825504260ed406f8667002e241c0058764829f14b417d414b882e0054064827f06d2081c1e386fb23ca0b9c17482d70f3e165434183c110164c843b882df02964bea064c01525ba0cec9dc868f05be0afc16f82e901921eb41984015a77200541bd92dd21c6053c03f821b03460bac01381ed0d6a02bc17485fd05bd068e3368206829f00540a7837b0c224ee400a837b25ba4b4c0db414f8cde081a00ad3b900020f1c00a916f0982007c64182d8802b081c1e3814f04aa21a40a78207080a4ee412b8667005209541e3924f18d200542d683b50346)) (q (ReplayFast.packedGroup 6 0x1d3c0d441db835a02dc011807f00e60ddc0b38027035605940e3c62523521ad403e40738d3201cc51841af8e52490a08cc0e712a63abc08c82708353055405e81a882fb05f478e40fb81f63e2c10e8f848353393c72f82311cb905de7c4827b1f2d04c60cc843a821f00f40d140238046059c0e180b7004e06ac54481bf021e0594264924321ae24ec3378348821f09ac546402382ce070c011810f21ad03ee12d827b1f05008e0b380fb2352008c05b81770d6a0ddc12281310c4905de05b81ab00fa091c312824506ee09f207dc02302ce02dc01381ab097a132417781652486199c337866d02ee1464123806726c6099407d819d850625720bbd1f307e60abc49a402382ce070c05b8027035606b41a580ed02ee435c0118183a48605962a78729247a0572011c5970c5e12f427d83d70cde00b422d80230a2e07bc063816482ff3ad410e8eb282ef03b43128167016e0d2c2c781ab235201f434f86b50e9a05fc1bb80c7077229aa0b3c4c3004d059655490d5155d02de01384c301aa02dc0338091004e05942bb871d099e46a20b2c0d500fe047a05bc0d500fe02dc08f413d951628c40ef8942823f047c09dc2731461047e139894303be2a2a05bc0d5035606b405b8183023d02de01380d5016e06b401e81a3023f09ac31240eb81d6077c16d8a9081d7250c340894881ab132401340cf858a0032011c597004649e205bc4bd004d02b6817821d2069021612d902c80ff02140d5802723b601fc2618d0681172d1c15f898e810b06ac013807f0b32074c1f8911923b501fe08791da804f0d2c013837706f201fc045833b009202b495f8625010a0a72056c34b004e0ddc1bc807f0116012419d8833015a0f4420a82c907ae03ac1fc40ad804e0de414e802706f201fc045833b1066105c08b83d7214207d203fc02706f201fc056833b257e20cc14e83130f16428408b40ad804e0de403f862506ee0cec14e804906960216164934280ff0004042802706f20ddc0d581ad00fe05dc38092bf037e000405680b71f2e3cec8218417038a049c12e8ede816f016c09d40ad84e60cfa03fc02706ee0de41684027804e033c19d808b04d610aa013c0cf0676009c1bd800b2462000403f808b035606b411080d5016e02b40a3811f2246060a08fc1470666157c28c40b78d32138405b81a905c10356918800100b604ec27081f9023e035209dc4f5099e1144424411f80021a64270821d0cde449483f40d59fae40c4112900c815b133c279854d0759009e1bf80cf067602b4000807f010a022c0d581ad0796009c08f813b03da4d9c8d490b50279009e0d580cf0676022c03f80d50002009c09d81ed208e46a409ec7010d6a02bc840821d20e90356000821b23e60e5c11080330a0a02bc38085e5210d009e067833b010a01fc05683cb01aa17240138285019e0cec087866d0cc2007416f40d58b92009c142825d074d02b6067833b011604f41bf80ad01aa01fc04281ab035a08dc135842b03da088428c8165055e18141d1839923c61d4c0e340d583560f64000808504ba04ec17380d50586003206ac19d067d02b61bf80cf067604f4000807f010a022c0d58a9106a206fc0b381af01aa097439780ad02761074291842c835f112c019840d07ba0abc03786510b261bd440587fb229a13042014167a3e60e5c11084f902ce107209ec0cf0676022c1a58075187a04f42258351061a147c15b81bf049e1d643b381af01c2030c32880010e02007209ec0cf0676022c1a5807505be0ba40ed821107b2007c1de83fb0f1e1d740df824e819f033c076813d0539033e0678209858a0822067c37b001648c407680cf003e1b4c7a182a1185e12e405e42a1801648c40768e6701e2077476184b904d6341c1c987f5266d0a6e0768190819f0dec06782098016003209ec2e905420f4c19d82c907ea082409e8625251a168406182df00820a6c198420987ea0d2c13f820901d20b9a08bc117082d0a861fa833b106600141bf429f88ae11b2143c457088d00be233802e84f71194017407b80f600ba139c535005d09ae296802e84c71184017425b88be00ba10ec459005d0856235802e837f18540174167837e059a077d12101dd05ce1f7817283d703b40f54017802e20ca0c9c2bd0429042e08581928413000413d41f98bbe10f20ebc3ed03ad07a61f681e8804715dc2cb8695099e429430584f12246001c01141db85860af42454187a35e133c2f5417991821894971839282eb0cec0ec90e30f29059e79b850120f1055e24084b709d9052e2cb82a680f301e40174149825e051600680ed053e0b9c096c341183e0cc2093c2df057a0a72091c1b9030e026208fc02711e1046642c8f668227000414f4029805244a48238497225903be88587ef05550066270801881d71e2c85086ed060902ce05984b9005d036e1f182c703f102ce25e80b280b3016406d8e6b04d63a5206dc26904de3f6a059c0330676044c06d845701de02cc226830f0c1603ac3fa838300f64b3c30a82d7024503ae0598457089a0fc40899287023102ce077801f0da600cc19d811307e202cc0758381023e049c0ab8246824f4bdc1c040eb80660cec00286eb023e0a1c0ba40b381de007c019811308ae0fc407590e30ef61d6c0598144824719bc71640eb8da60cec075811f043a1fd445283930662) (ReplayFast.packedGroup 6 0x4c035809700ea02740dc837b00c219bc034406181da015c030409d804e00dc67740759b1e009c8ac406b812e03540098d4b008603b4071809d01ce0fa48ba933722d2036c07f810121ae07540d88d9f097a062410e81a31b39004e06d80ff0202035402180ed002601ac8ba809725ce456437f837b01ce45a499b814d17924b2c35a839300ea369a04bc4c301a901ae00980db01aa130c07f80f90202035407692e71b1e01848ac866f06f601a625e866b013e02f2030cdb904b609ec6db8db50dfe47dc253867080270354009800700c201a4097814c80d3036c07f80f902020354076857700d2019c5ea8d8f17ae21fc25b849909460614135817880d303542bb80db01fe03e4080806b0d6a01a404b80631b6e13f46df409781da015c090406b82de3eba034c0d501da0e4c0bc88c125c2025c1f4802710a6363c326887e80c3036c07f810101aa010c076806100d601a403681b7021e365c08c8f3d044a365208ccd9f1b42096c0ab86c51b49043e003919b078e14ac073410b9c8609ec72340ef843a3a3a06fc25b04f63a3206dc0d522b2009c06a86ff098601ec6ef40d58412088a057c2d70646461c952409fa5060f1c1d28648811736e46d084bd1105020699b8daa80af12f443f4053897a0bba021c05700a6010c07680811172130c0ff40818592010c039c2bf14a5017e07682c90115015e02f805324de010c07684bd00e61bfc4ae837f00ae0f2c943816b251a0e946f4911904d901ce02985990c5e03b426187a70a9e09d4039405f80a6456487b926f0086015e07686b500ae040407c80ff04fa369c6df809b097a446405c40578d6a0bcc12382c107c5014e0218053001612ca029c043001a0aec16f404387e203b40218053250e015c8ac8bc9114a09da02bc05307e24a1c937804301da0caa029c5a1008614140218169253a037c06e805700a604ac02f80270361015e0b485a1008603b40ec800b17920de40eb91d50a1e04ac0ac910b09c205f2029c0ed03b207ac1548645093e04a2021c0430b4203fc07c810107e203b4029800b21c62f241c98057039e02041bc81d7036e04ac0d98199220a042c2708e151d1611fc74d4081816602bc35a80bd1ca6053c26584ff08ea3a5a02bc16102d202cc05786b5017a369c726809f0995014e11180438b4203fc08083f124de04fc02b825501de1ad413e8053006e010c7138e1f0986087202bc4bd01da02f42cc83f103a616843e3926f01fe0404317839300ae01d40d5915901b501d627e84c3089e367a02bc0ed017a04fc27d926f01fe040435a80539b4e130c01e91a91d22087474b405180a609e40288027021e0252028c05104c619bc81d40538c02471c2248051005e19bc81940518cde3832027c0811bc6013c10a80d4809f013c0408de302ce015a027c0811bc6013c02880531e463e9c7dd80751f6e46dc7de86c102a901d60408de300a23e9c0298fbb0c1e013c79186c70d863f0489e8fc280af3f1402b866f1f79015e04086130d921b047db8fc303521b047e186c51f82184c03a80811bc63eec2408057023204c20aac4551f85039604d91750eb60392040c15508fe3ef40d68155004e068425b84c50132066c77980810329066e0aa8027034212dc04c819b1e8506860aa84c702aa009c0d0809908fe3ef40e386c11f860ce40cacf23032a3d0a0e3c155004e068404c847f1f7a1b141c18fc103b20bfc0cd8ef2834312e40aac1551f76096c06ac0d51f7906162cb912c82ab1124300860b1f7a1b047e1407584d614bc03a8fbd038e1b247db8155004e04620aac4fb00ea3ef43608fc30d923edc0e3852f04d6148c0d08435013210bc2be81551e4613fc23a8fba82ab018c19c81852266134a03ac26b00ea11fc0ed407584d613ec0f681df00ea3c8c27f8fbb08ee05546f1407580ea11fc6f141ed84d614bc08c41db838e14bc135852309f6076c21a8099085e15f40ef85ff03de3c8c0f68fb70d8e480c7e041ef838e09ac27f84731f7507b689d833909ee13ba0efc4fb1f86484c27e8f23114e3eea0edc1c71bc613ec0aa41c789f63ef436086c50d923f0c7e08fb709b223f20d4cb1311f906867de84fb0d8a1b247e08fb709b2009c47e416783423d0a0aac0571f7605542378fb882ab015c7dd8473005d01d602b84551f75015e13181a900ae13ec27f8f23067a3e9c11991ed1f6d015e0d481551f7201d40b381c71f7a23f436284b7067a015c7e041c782aa11e47dc41ad8d923eda0b3c18b00a605547dc81a902623f043628166826317a409884db053e1efc8b182870be2059a098c677026244120d4c1551f723f0c360816788f23ef20aac44100ea109c06a84808263044c34d4119896e0262087c4c1013103563378fc481a7130c03d40b78786003203fc3fb0f1601f614a8330806300c41d74027804e130c011c023004e06ac9e386ff0992435c25e82ef030601cc0698bc904d6251443b88530e2e3902039c26b0725008e01381ad02ce008c03984bd021d01ce0b38023007a03540488067016e009c0d5862500fa12f40984023804e13240d68027016e059c0aa807f0046046403941558aee48542aa84cf0b4a46a433780fa823318bc9498557185e252c4c881551cb101ce0b3807f004602dc01381ab035a062c039837703b6071c27d9243023212f4177866f0cda))) (q (q (ReplayFast.packedGroup 6 0x8607680158996003e26384c30972003c02280150042026401b804905be320c0ec833b04fe0cc41e0868300ee041c9488730806f00dc024c01f0f820b9a01bc1d90676116c3698049078e095401b84dd04fe07443cc404983ca0cea010c0450986002c2638015001e0cec25c81e4802b011400784c7098612e4024802100160cec05e81dd0662012c00f83e706f21c8c00a8e7a8097002c19d81dd017a1b4c0258c1f07fe2f3434192391d05012e005833b002e10043fa8369072639ec35288a51d090086024833b013204cc1a083eb0e460b9c0108069009601aa024c33b078a426c00f804902660fac207866700ad01260058148808b130c14e84b90986131c19d804906820454039805f008a0032039c4c3098e0cec0078049022a20cc25c834100d616843128055054a15640f8806f8c7209fa02ac01f05d20ef42544049898612e41a084c709860a740ec833b066209fc02482df032617843c540498986131c19d800f03b212e40378049053a01140068055014609fc33182e719064af4120405584fe0cc403c82df00aa01d2024c4c3053a130c25c8341098612e4263833b00e6076400781dd014609fc1b0833100920f641fc878b0f6a4c4416f866305ce320c427407380de130c26381d9067612e4039807b06a20114201407b8986131c0ec84b900de0cec039824d06c207ea039c4c3098e0764007833b00e60a74198827f05be01e62748c75032501ce26384c3001e076419d807300eb0414399878f053a09fc1ec822c80e7131c26181d9067601560618049053a0cc413f80c706c2164420b841f0ca20152037c4c3098e076400784b90132040c7b284c3098e07641c3405f828a0cea01bc09900430b5c19882e904fe1a0c2c883c104ad003e01080370972131c261833b01aa026402f86eb03b201bc1f681eb001e040c12a90ef22262ecc99b808d070e046a037c33b051a01ae19884ad05bd017e1f3833b00be076403580cf033e079a035c33b08b6033c0f383c7231a037405d405f8676035409980cf03ce012e94b831b2409008626184b9098e0cec06a80990096149c37581d90042007a025c4c3003e00dc25c84c700960fac02bc33b06820cc403484ad25060b7c33684112225012e26384c309720cec06a80990f96064201bc0370cce198425c84c70986015c19d804b003e49fc034404b8676116c025805e80d30cc41a08c1f0019017e067833a80af131c26181e70675012e1e3896b11020954208858a806f12e426384c30676194416480d5013201bc007840d018e012a010c6d30702361a007c043001e0b244d6400f801e03b495f852f0c49003e00784c300ae1bac010803700ae12d4076805f16b6046c04d800f097202e202fc0ed006e07ac02b84b5001e001c02f811b08fe4ccc7bc823d1e89017e0f980b5007e048a01bc0ed045207ac12a805700be008401b405f8426271201bc057096a003c0768eb101ee03cc6e98e5b08fe00dc7bc808d19a5015e06a84c3001d008607680d503b20df2007c021070a003a029cd810cca0aba007c06b00e6014c02b802100d2026403c8dd300be03e46d980ed001e44648bc400f8b32026403c8dd307e20bdc007812280e7015c0108069013201e4029917b1ba501ae171806980ae014c01080ed097a01ec08a81d9040d017e08080ff1b35015e01080be80a703b404a802181aa004c02180ed00a6008408080f901fe0b2403984bd00ae363c99b805f00d236746c0827b1b41017e07f80f90202363c25e843b0b5a177c62f811c80af435c11b8e4504b6087472388491c850086010804301aa004c029807500ae12f404b86650cde027403580f300be375410e8e2880bf13e46c082af1b7a36d46d7828f00bd01ae04e806909f23604157806b1b1d027607e80f7005e02746c08e4281a300bc10a8e8e812f01d404b84f90b8902a6717827b1c41025e04b809d0151025e12d821d012d02a670c827b1c45027607e802f04c63a3204bce1b01fa3a3a040c27b1ba9008606780d501da010c86b80270026014c03a80810cc219ac04b80a9187a008204bc66b01da435c9b19361074e01ac030408181da010c86b828326c64d8404e806b02fd01d604b80cf00ea12f407682830102460a054d12b0732444a04bc0a9019e0a0c03ac4bd2251015e02b805300ea034404b80f701b503460688075072e03ea06dc09704c603f472240d180ea015c02980d50026010c0bf80f300d60abc45f809d874e0954092409780d203cc6db821d1b6901d602b80d50026010c27c807500d6025c26791a9276a17ca04bc0d50026014c02b807501da2574021806b09f215dc27884ef21060a0c33692cb235207da03ac4f904ca113415785970d1201c433b820a80af030c00980430592015a034cd9d043a367a02bca2914ea2a24318874b10224922029c04301da014c44184bd01a9014e06a80ed00a6015a030c0611dae09ec76d4061843a096c76c405f80be0a041648b4280af018406a8013008603b402b806b04ca03dc07c80ed097a02f40348dd7043a3752035c2c901a1018606a80ed00c212f443f806b005e098c10a8ed721fa3b62035cfeb0fba16b48918263042a3b6a034c2550942042443f8399225d018606a801301da0b2425e8073017a21fc13282551b6e44bc10e8399021236d2009c0d501da036c08080f901fe) (ReplayFast.packedGroup 6 0x13e0009159004e0de41bd80150dfe12f40e188bf017a029402f804f1b32363c6ca8225047a365c865808a809f01a40278e41122a090c8658e7e80d30924117823b1cca38f48658e6c80bf000437f9159002a12f405e80271b52003c0009159004e005437f84bd017a0dec45f80a500be01a411d8e5480d3003c0009159004e005437f84bd017a0dec45f80a500be0714034822f047639948db8e5080d3003c0009159004e005437f84bd017a017c1248e9c80bf366402882151cfd016605591b10409015e340895a8057017c015825b20d1015602a8263005e41aa02ace29043a3882024c50924d101162d18678808700d427385ad0042004489140418082096c10a8e24808338ac1319076806700cc70e827b1c5500ce017821520d900c60188e25043a3872018c02f04c641a2015c05f20d900862d784330919007e34687e0803702046ec4019800215e4005801784f2026200ac4c90001002e000817106ee05940db40058a9a153c8be85128003006c00c800b053a0cc4002800105ce0ef400a800d002e007c16f81271ab2204c3c9836f0fe1007e1bb81f1026e032200bc00b002e0b9400f834b0061006e13f801700160a7400d83af05ca0d8c00fc019002e105c198800500020b9c00a800d00160a7421285bb04b20b7a00dc27f00160a74002824500360b7c198800105ce3564149880a803700640b88331002e105c2c9800b053a0f5c002800105ce0054006825507da1304641870121e61fe484e86f50f3e194434f9113041a0ab40e6821706860b54022810d061e02ac2ed86188033002c14e800500020b9c1de82e90662005c20b859308360ebc00a800d09820d046418485249217b4659880b067e09fc3d787fb02821b6436d867f0c46011492c84f4802f005c198800500660b7c6ac880b0ff6002c14e800105ce0ef492b833f0032035c03583ae80330cc4002803305be356400082e700160a741de801710261e4c09c82a3057a1fc200bc331000a00cc16f8d5910261e4c17482df00160a74002800105ce0ef41aa81270fe1001600b819100160a7419d8017000a09fc15a92c908561e2c85092bf022d005e19d800b022a4f7400c827f002e0b7c198800b03c20a7200cc00b053a0cec08a93dd002e0b7c1ea822302260b9c15883bd05d20d5403f40178016088c2d0842b002e002c02a829c802f16842158015001a09540058223053a05cc037401580160054174801704fe00640ec811527ba0ddc015401980160a7400b827f05860f6408982e709820d04641862b026e11f200bc00b053a0f641dd8017100a1e4c0e44017802e0004173914d0035005e005829d06760b1c1ec801505d20eec09b863907f610ac3c592bf21420cec005811705390056188801f002e105c00a88cf0681005600a8040802f002c14e835900160a7400a833b00660b7c15c83d3062203a200ac00b053a0b1c00b80050029005e005829d058e03b41dd811527ba0d5411f842b0b42015a00ac27f069a1a0c058400b80320ba400a82df07b6010c010835306be09fc1d7811300161a3c173800d016e135420b82530b2a4a9440587fb0e1a453400b83410083130419d40218042105c00a82df00320ba419886530b220b5c923880d0ef2012400583af00820d6c7648151040610aa024c01905d2491c4078769002a0b7c070800c804300641748021059a09fc08982e7071616540e1924710161fec92b833f009201641d7800b0925012600c82e9002a0b7c2ca9247101a1de416b8634802f20443a5880f0ed20e540e183db018a005c15d8d0b039500860e1801505be010c01082e700020a5c19d40218b2a06ec0e1801905d2005416f83db05ae491c405880d0ef20c8c02c83af0016003405b8200802b012401080150ff2427400c82e924920cc2010c04907d20064174838907160edc05b840900160d2c1d78021082e0164057401580d20034902834b00160ebc00c82e905ae0f7c00a841700b24a942ca880d10221de43a583250396083c4104015806602cc00a406980d2105c010c0330676008400c80b280d30fa400c82e9037601a41d790e304fe0b341a9868321e645742a092a50f0e202c13390e880d3010c2ad914d068212ec13c404380320ba4021833b00e60b7c019841700d209fc96e87df075d01a600c82e900860cec03982df0066105c1f4800105ce01a405b825080e701cc20b8069001a010c19d800105ce02dc00c82e9032e0cc2039c28b00d2003400c82e910820dd2034c04306760064174800b075e0d7c034803306620b7c16b85052492080c40681510fd101a600c82e900160ebc3ef841680870a6c00cc7c100860064173404380864afc215852f075e09ac1bc81691131010e19d909b04fe01ac1d7800b008642dc8f2800d0a9a155c1e481fd05ce013c049806880d74afc297842a803713041a040198032029c16f909b04fe130464190f300fa1fe200cc41707ce0cec0ba827f0032097c0058017075e01dc00d82df084a0cc200dc3c707ce10240058cbf04aa0a640f483370652320c4388bdd0035015e14882de80331b4c1f3817504fe1a0c006806b001a0f9c0ba827f0676033c0fe8057009e0de457d879500320eba035c12d0675017e13d821d20ed01661748153082d015e027920d246248e44ba8e09049640fa025c26300b100de056827b0109)) (q (ReplayFast.packedGroup 6 0x3c004801f002200548b8867100f6006c00682eb250e047a005c00900f2004400780810016110407d802100f619b40158037004e05ac94681110066074c175801c8067110402040218012003c008801500ee05ac0d5808500710026008800f000a19bc01091df00ee02740b581a7035617fc3598085010202548ef809d105e1a7c00a867b0012047c0194021801e19bc02a800f002a19bc332866b00f200448928ee1004221fc05381b1036e4d5c9a2837b05062574028401180fe133c277800f000a02040088905030d00460078081008602540084043815e0054055808f003d0046057814100fe133c2778147001e00140408449224600a4008816f00e201e402e91990c3a1422020c0df01dd00ce03a8fa28063134433b809e805f1ce46f34029805208540178d4280532fe413d8bf0804b372471691ed1c250076137800c80130c2418583cb2359000e0018041000600c403c800300123fac894804b00bd002603c8003008200c47f58da3225237ac7038283008d000e0018427006619bc00480ed0c020c3c87e808700f221fa004c003002a4ed40458601061e46c403c8665127e014c140801d12dd000e03c800300520094003906d0cde41ca003c65b0102010c04d8009000e448c2b185ad086e139404c40299ad635242ef817a8007009430982151c3a2ffc00a86c51c62018c02680492362000c030808100520aca031c5e90d5210ec00480070cb6158c0564049809a125c024406182f2481c2808dca8087010c8a2405b8726016c0bc405980b2389c12d8e2c80b3098c10a907880330164131801880b3380c12d8e04809f01ac054404784d2003201ec047205e00bc702401b803608540178f848077047c4444039823e05da013c015023d002e01c803d0016009c031932300ce020c032928d000a00ec05980fb00c23cdc0e2813a807700ec13d8235201500ee13d9050807300f40058027002a062c0348089007200146b881b30076013c7818f0123be09ec782404f89f6013c30980730a2208c43609054809f013c28890511eee137c51880590279013e027905123be414a027c04f23be19bc04e404f8162417a01dc02700d200e40d98089000a00ec01e800b009e13e428891df0122089c89b409181223bd413d8ef8812344dc04882351fa9024613d84df1fca0c5c53e404f804e00e46b88089000a00ec01e800b002a02441cb80a1014a3d1c77b84df1462013c09e40a5811200140488397044e08e47fa40a19fa6089c805409180720224002803d00161b248338f0d09be0d7453e4073a0a241641188f0280d3005400780908017020400a807f099e1c1c38e80a50016024201ec081002a00f43839236807b02840fc8015016a00f401380691fb23f1c039809100ca08d47d54073802a02d40fc80691fb201cc21f86c51fb901a600a80b5084e009c05b8069017201cc21f86c520b502e62138015016a009c034803d012201941159000816f07e400a80b5007a1b2423d809100ca089c80740b5807a019c2388090816714642ff8081028502c626f82f8815f133c052405781d6015c09e40ad81021392000c84300010116022800081573ebc00040a7835e0002052d2150001027e1698000813b052c000409b8346000204cc3150001025e2ec8000812b18bc000409385120002046c8bf0001022e9658000810b456400040818b2e000203fc577000101f637c800080f71bfc0004079897a0002039c4b70001016e2bd8000809b15e40004047842a09ec70040218c0246c418782ae803f120410c4019842a40d2005c1a70c6500160008005005a05c42cb85a3003e009c345818124f2057401c80190015007e00a80050b46165c937802d00b605c40db81b106ee0de43378073003e4d1401091f7224612f42d685b70d5e058c06586f90cda053401f933705060abc444895d043e06fc81f40218362165c0ae82190aba255c060401f82e206dc1bb80730362165c02d86951f5e011c34486af224612f4008802d009a0082005c55d0181001600a8005099e007c965833b01aa4c949ee8f74800b05c403c8001248606bc0d881b7000a002c3579345224501e60b880778306000203ac15b12121e8c03a83bd0d06078a03ad1d116f61a145e24073866e04d2037c0d11b4901ae10a802f20dd01a682c81f920a100868a2843b0042139a02dc0010b2e00b40b8805b00d215dc267869500d649e435686af2332177491e91b122462f3c2d784bd002212340c6856680d3000401681710d320bd46b68f9900dd016e00086f900024b2c034837700b61a62034d1cd02e2060a00cc01924860ddc0b8868b24de210c25e80150cde06d4034406f82e20ddc345851903060c0418191bf02da210c25e80150cde0bbc0ce803680d7165c1bb8171028249e4345818e80d3047c07d405f8506003202dc57b248501660078001097a005c027c05900024564013804f00d201ac25e80150dfe017c1bd815f001e19ac906889b00b625243418e35209a08ec7f8406b8186028c0788daa80d3000425e804f002a1bfc02f9159004e0de41bd800f00b219ac8f5889b00b601a400982610d4e034c705406982be252434180d921963b9202cc00f000212f437f9159004e016202fc00122b21bfc1bd805f004e12f40078058809f00048ac802706f61bfc25e800f009e016402fc66b013d) (q (ReplayFast.packedGroup 4 0x1e400b4001801e005400180010cd609ac02d400184d601e400180050cb646a400a8625128a0004009803c800b0054001800504d618940118084800b0054001800504d618940008013003100160018015128a00143528058800b000c00a894500f21a7c00f9129033200d421b80310d621834002861b04b613fc1318024800b0704017400380f2003c0028003000e10dc3a98003001e001c354913f228a145c0d8816b037a01ec00a803a800f022c001800f000a005403e866d000e06944988015127e44a44a089491272164446285751966033449a893717fa0032003c00f005a000c002808100fe116c00380ab01261d4c2fd80f48007020404a801100064d4434c8009001e0014040800b003605ac946830f0285006e00d8011001e009a00dc37b0109002e00d844901f5000e004800f001600f4007800b003a000c336800f0012013a00ec00f0012002c00f91b1005201e400a80810c4600740109171061e01b433885b71216011428581b1023a00fc07240218c46002c01080090022003c00d928d003e01e400a887f23ee19c403d811e80430074311800b00120044007801500de042c00d928d107e0084046805700f619c2010c01505d6025c02b401d8016188c137801d01460024008800f002a006c946800d05d6025c08f401d8146) (ReplayFast.packedGroup 0 0x1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31328 : (runProg 6 (evenMask 217) (s31328,get4 s31328 0) p31328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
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
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h44 h60 h63 h64 h78 h80 h88 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31328 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,Z7579,(R u1 Z5 1)⟩,⟨Z926,Z5003,Z926,Z926⟩,⟨(R Z1631 u64 64),Z6016,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2604 113),(R Z6819 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z174,(R (R Z4162 u14 14) u78 78),(R Z7796 u64 64),Z174⟩,⟨(R Z1143 u88 88),(R (R Z5133 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1868 u108 108),Z6254,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u60 Z2958 60),(R Z6977 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z370,Z4556,Z370,Z370⟩,⟨Z1352,Z5420,Z1352,Z1352⟩,⟨(R u44 Z2199 44),(R Z6448 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7238,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z560,Z4839,Z560,Z560⟩,⟨(R Z1462 u124 124),(R Z5655 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2363 109),Z6681,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3593,(R (R Z7443 u64 64) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3990,(R Z7633 u88 88),(R u65 Z32 65)⟩,⟨(R Z986 u84 84),(R (R Z5058 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6068,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2731,(R Z6847 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z244,Z4210,Z244,Z244⟩,⟨Z1174,(R (R Z5158 u14 14) u78 78),Z1174,Z1174⟩,⟨(R u104 Z1963 104),(R (R Z6304 u80 80) u88 88),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7029,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4739,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R Z5473 u103 103),Z1382,Z1382⟩,⟨(R u44 Z2244 44),(R Z6488 u88 88),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3373,(R (R Z7306 u64 64) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u44 Z583 44),Z4896,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u93 Z1488 93),Z5711,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u104 Z2469 104),Z6725,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3641,(R Z7486 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4078,(R Z7676 u88 88),(R u65 Z67 65)⟩,⟨(R u20 Z1004 20),(R (R Z5092 u14 14) u78 78),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1765,Z6130,Z1765,Z1765⟩,⟨(R u120 Z2773 120),(R Z6889 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4362,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1209,Z5212,Z1209,Z1209⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6356 u88 88),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7082,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z501,(R (R (R Z4760 u14 14) u78 78) u103 103),Z501,Z501⟩,⟨Z1408,Z5527,Z1408,Z1408⟩,⟨(R u45 Z2297 45),Z6536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3427,(R Z7398 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4924,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5789 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),(R Z6747 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3726,(R Z7509 u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4142 u14 14) u78 78),Z7725,(R u65 Z115 65)⟩,⟨Z1096,(R (R Z5113 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u44 Z1827 44),Z6198,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z6941 u80 80),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z347,Z4486,Z347,Z347⟩,⟨Z1322,Z5252,Z1322,Z1322⟩,⟨(R u44 Z2152 44),(R Z6404 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3196,Z7165,Z3196,Z3196⟩⟩,⟨⟨Z539,Z4803,Z539,Z539⟩,⟨(R u20 Z1424 20),Z5592,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2324 109),Z6592,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3530,(R Z7421 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z786,Z4968,Z786,Z786⟩,⟨(R u29 Z1567 29),Z5974,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),Z6793,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3813,Z7552,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R Z7587 u64 64),(R u65 Z20 65)⟩,⟨(R Z932 u84 84),Z5014,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6024,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),(R Z6826 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z182,(R (R Z4168 u14 14) u78 78),Z7844,Z182⟩,⟨(R Z1147 u88 88),(R (R (R Z5140 u14 14) u78 78) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),Z6272,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2979,Z6987,Z2979,Z2979⟩⟩,⟨⟨(R Z379 u40 40),Z4584,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1356,Z5426,Z1356,Z1356⟩,⟨Z2229,(R Z6456 u88 88),Z2229,Z2229⟩,⟨Z3320,Z7246,Z3320,Z3320⟩⟩,⟨⟨Z564,Z4847,Z564,Z564⟩,⟨(R u29 Z1468 29),Z5667,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),Z6694,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3613,(R (R Z7452 u64 64) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4008,(R Z7641 u88 88),(R u1 Z39 1)⟩,⟨(R u20 Z992 20),(R (R Z5062 u14 14) u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1723,Z6084,Z1723,Z1723⟩,⟨Z2753,(R Z6855 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z268 u14 14),Z4246,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1193,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1193,Z1193⟩,⟨Z1975,(R Z6326 u80 80),Z1975,Z1975⟩,⟨(R u60 Z3009 60),(R Z7038 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z469,Z4744,Z469,Z469⟩,⟨Z1388,(R Z5483 u103 103),Z1388,Z1388⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6496,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3382,Z7318,Z3382,Z3382⟩⟩,⟨⟨Z594,(R (R Z4908 u14 14) u78 78),Z594,Z594⟩,⟨(R u93 Z1492 93),(R Z5726 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2498 49),(R Z6730 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3647,Z7490,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4096,(R (R Z7684 u64 64) u88 88),(R u65 Z71 65)⟩,⟨(R u20 Z1008 20),(R (R Z5096 u14 14) u78 78),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1791,Z6148,Z1791,Z1791⟩,⟨Z2778,Z6896,Z2778,Z2778⟩⟩,⟨⟨Z310,Z4396,Z310,Z310⟩,⟨(R u20 Z1218 20),Z5223,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6368,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7101,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4766 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1412,Z5536,Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6552,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3464,(R Z7405 u80 80),Z3464,Z3464⟩⟩,⟨⟨Z748,Z4928,Z748,Z748⟩,⟨(R u93 Z1530 93),(R Z5830 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2521 113),Z6773,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3739,Z7516,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4147 u14 14) u78 78),Z7736,(R u65 Z125 65)⟩,⟨Z1107,(R (R Z5118 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1834,Z6214,Z1834,Z1834⟩,⟨(R u120 Z2877 120),Z6948,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z351 u103 103),Z4496,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1330,(R Z5269 u103 103),Z1330,Z1330⟩,⟨Z2179,Z6412,Z2179,Z2179⟩,⟨Z3207,(R (R Z7190 u80 80) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z544,Z4815,Z544,Z544⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5601,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2329,Z6654,Z2329,Z2329⟩,⟨Z3540,(R (R Z7425 u80 80) u88 88),Z3540,Z3540⟩⟩,⟨⟨Z796,Z4974,Z796,Z796⟩,⟨(R u93 Z1581 93),(R Z5982 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2556 113),Z6800,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3823,Z7558,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,Z7618,(R u65 Z24 65)⟩,⟨(R u20 Z941 20),(R Z5029 u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6042 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2626,Z6830,Z2626,Z2626⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4172 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1158,(R (R Z5146 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1943,Z6284,Z1943,Z1943⟩,⟨Z2991,Z6999,Z2991,Z2991⟩⟩,⟨⟨(R u104 Z392 104),Z4666,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1360,Z5438,Z1360,Z1360⟩,⟨Z2235,(R Z6472 u88 88),Z2235,Z2235⟩,⟨Z3333,Z7285,Z3333,Z3333⟩⟩,⟨⟨(R u44 Z569 44),Z4853,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1474 29),(R Z5681 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6715,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3618,(R (R Z7460 u64 64) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4044,(R Z7649 u88 88),(R u1 Z43 1)⟩,⟨(R u20 Z996 20),(R (R Z5066 u14 14) u78 78),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1753,(R Z6112 u80 80),Z1753,Z1753⟩,⟨(R Z2758 u56 56),Z6875,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z285,Z4322,Z285,Z285⟩,⟨(R Z1198 u88 88),(R (R Z5172 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2001 u40 40),(R Z6336 u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7071 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z4751 u14 14) u78 78),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1392,Z5494,Z1392,Z1392⟩,⟨(R u44 Z2253 44),Z6512,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3393,(R Z7341 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4912 u14 14) u78 78),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1496 93),Z5738,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R Z6736 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3675,Z7498,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4124 u14 14) u78 78),Z7688,(R u1 Z91 1)⟩,⟨Z1042,(R (R Z5103 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1814 u103 103),Z6162,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2787,Z6918,Z2787,Z2787⟩⟩,⟨⟨Z325,Z4426,Z325,Z325⟩,⟨(R u93 Z1286 93),Z5228,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z6384,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7113 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z512,Z4772,Z512,Z512⟩,⟨Z1416,Z5546,Z1416,Z1416⟩,⟨(R u109 Z2316 109),(R Z6566 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3491,(R Z7409 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z772 u80 80),Z4935,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1553,Z5954,Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R (R Z6781 u80 80) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3761,(R Z7521 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4152 u14 14) u78 78),Z7761,(R u65 Z129 65)⟩,⟨Z1114,(R (R Z5122 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1848,Z6238,Z1848,Z1848⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6958 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z355,Z4520,Z355,Z355⟩,⟨Z1337,(R Z5286 u103 103),Z1337,Z1337⟩,⟨(R Z2184 u108 108),Z6428,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7201 u64 64) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z548,Z4821,Z548,Z548⟩,⟨(R u60 Z1432 60),Z5612,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2334 45),Z6662,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3564,(R (R Z7431 u80 80) u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4983 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),Z5990,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),(R Z6806 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3860,(R Z7565 u64 64),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3975,Z7625,(R u65 Z28 65)⟩,⟨Z981,Z5037,Z981,Z981⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6054 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6839,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4194,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1170,(R (R Z5151 u14 14) u78 78),Z1170,Z1170⟩,⟨(R u104 Z1954 104),(R Z6296 u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2995 u124 124),(R Z7008 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4734,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,Z5449,Z1370,Z1370⟩,⟨(R Z2239 u108 108),(R Z6480 u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3351,(R Z7298 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z577,(R Z4876 u103 103),Z577,Z577⟩,⟨(R u93 Z1484 93),Z5696,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),(R Z6719 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3633,(R Z7481 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4062,(R Z7658 u88 88),(R u65 Z63 65)⟩,⟨(R u20 Z1000 20),(R (R Z5088 u14 14) u78 78),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1760,(R Z6122 u88 88),Z1760,Z1760⟩,⟨Z2768,Z6885,Z2768,Z2768⟩⟩,⟨⟨(R Z295 u78 78),Z4334,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1203,(R (R Z5181 u14 14) u78 78),Z1203,Z1203⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z6348 u64 64) u80 80),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7077 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z489,(R (R Z4756 u14 14) u78 78),Z489,Z489⟩,⟨Z1396,Z5516,Z1396,Z1396⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6524,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3413,Z7386,Z3413,Z3413⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4916 u14 14) u78 78),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z5768,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3684,(R Z7502 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4135 u14 14) u78 78),Z7699,(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1820 44),Z6178,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 Z2820 120),(R (R Z6934 u80 80) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z332,Z4464,Z332,Z332⟩,⟨(R u93 Z1299 93),Z5241,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,Z6394,Z2133,Z2133⟩,⟨(R (R Z3181 u61 61) u64 64),Z7131,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z531,Z4779,Z531,Z531⟩,⟨(R u60 Z1420 60),(R Z5560 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),Z6582,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3508,(R Z7417 u80 80),Z3508,Z3508⟩⟩,⟨⟨Z782,Z4955,Z782,Z782⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5962,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2532 49),(R Z6787 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3765,Z7533,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4156 u14 14) u78 78),Z7785,Z159⟩,⟨Z1127,(R (R Z5129 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u104 Z1856 104),(R Z6246 u88 88),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2927 113),(R Z6970 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z361,Z4532,Z361,Z361⟩,⟨Z1346,Z5296,Z1346,Z1346⟩,⟨(R Z2188 u108 108),Z6436,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u120 Z3304 120),Z7209,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z555,Z4831,Z555,Z555⟩,⟨Z1445,(R Z5627 u103 103),Z1445,Z1445⟩,⟨(R u109 Z2357 109),(R Z6672 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3575,(R Z7438 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4994 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1627,Z6006,Z1627,Z1627⟩,⟨(R u49 Z2589 49),Z6813,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3873,(R Z7573 u88 88),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3878,Z7582,(R u1 Z12 1)⟩,⟨Z927,(R Z5004 u103 103),Z927,Z927⟩,⟨(R Z1632 u64 64),Z6018,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2605 113),(R Z6820 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z176,(R (R Z4163 u14 14) u78 78),Z7835,Z176⟩,⟨(R Z1144 u88 88),(R (R Z5136 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1871,Z6258,Z1871,Z1871⟩,⟨(R u60 Z2959 60),(R Z6979 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z375 u40 40),Z4564,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1353,Z5422,Z1353,Z1353⟩,⟨Z2203,(R Z6450 u88 88),Z2203,Z2203⟩,⟨Z3317,Z7239,Z3317,Z3317⟩⟩,⟨⟨Z561,(R Z4841 u103 103),Z561,Z561⟩,⟨(R (R Z1463 u84 84) u124 124),Z5657,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2382,Z6682,Z2382,Z2382⟩,⟨Z3594,(R Z7444 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3991,(R Z7637 u88 88),(R u65 Z34 65)⟩,⟨Z988,(R (R Z5059 u14 14) u78 78),Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6078,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2734,Z6850,Z2734,Z2734⟩⟩,⟨⟨Z247,Z4212,Z247,Z247⟩,⟨Z1186,(R (R Z5159 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u104 Z1966 104),(R Z6306 u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7030 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z455,Z4740,Z455,Z455⟩,⟨Z1383,Z5475,Z1383,Z1383⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R Z6490 u64 64) u88 88),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3375,(R Z7308 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4904 u14 14) u78 78),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u93 Z1489 93),Z5719,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u104 Z2475 104),Z6726,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3642,(R (R Z7487 u64 64) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R (R Z7677 u64 64) u88 88),(R u65 Z68 65)⟩,⟨(R u20 Z1005 20),(R (R Z5093 u14 14) u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1770,Z6134,Z1770,Z1770⟩,⟨(R u120 Z2774 120),Z6891,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z300,Z4370,Z300,Z300⟩,⟨(R u20 Z1212 20),Z5213,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6358,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7083 u88 88),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z505,(R (R Z4761 u14 14) u78 78),Z505,Z505⟩,⟨Z1409,Z5533,Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z6546,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3460,(R (R Z7399 u80 80) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z724,Z4925,Z724,Z724⟩,⟨(R u29 Z1509 29),Z5800,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),(R Z6749 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3733,(R Z7510 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4143 u14 14) u78 78),Z7730,(R u65 Z116 65)⟩,⟨Z1098,(R (R Z5115 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1828,Z6200,Z1828,Z1828⟩,⟨(R u120 Z2871 120),(R (R Z6945 u64 64) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4490,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1323,Z5253,Z1323,Z1323⟩,⟨Z2156,Z6406,Z2156,Z2156⟩,⟨Z3197,(R Z7169 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z541,(R Z4805 u103 103),Z541,Z541⟩,⟨Z1425,Z5593,Z1425,Z1425⟩,⟨(R u109 Z2325 109),Z6594,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3531,(R (R Z7422 u64 64) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z787,Z4969,Z787,Z787⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5976,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2553 113),(R Z6794 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3816,Z7554,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,Z7588,(R u65 Z21 65)⟩,⟨(R Z933 u84 84),Z5016,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1654 u88 88),(R Z6026 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2615 113),(R Z6827 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z185,(R (R Z4169 u14 14) u78 78),Z7846,Z185⟩,⟨Z1148,(R (R Z5141 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u109 Z1917 109),Z6274,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2982,Z6989,Z2982,Z2982⟩⟩,⟨⟨Z380,(R Z4628 u103 103),Z380,Z380⟩,⟨Z1357,Z5429,Z1357,Z1357⟩,⟨Z2230,(R Z6458 u88 88),Z2230,Z2230⟩,⟨Z3321,Z7251,Z3321,Z3321⟩⟩,⟨⟨Z565,Z4849,Z565,Z565⟩,⟨(R u29 Z1469 29),(R Z5672 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2393 45),Z6704,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3614,(R Z7455 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4024,(R (R Z7642 u64 64) u88 88),(R u1 Z40 1)⟩,⟨(R u20 Z993 20),(R (R Z5063 u14 14) u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1735,Z6086,Z1735,Z1735⟩,⟨Z2754,Z6869,Z2754,Z2754⟩⟩,⟨⟨Z270,Z4314,Z270,Z270⟩,⟨(R Z1195 u88 88),(R (R (R Z5166 u14 14) u78 78) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1996,(R Z6328 u80 80),Z1996,Z1996⟩,⟨(R u63 Z3018 63),(R Z7068 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z475,Z4745,Z475,Z475⟩,⟨Z1389,(R Z5486 u103 103),Z1389,Z1389⟩,⟨(R u44 Z2249 44),Z6498,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3384,Z7321,Z3384,Z3384⟩⟩,⟨⟨Z599,(R (R Z4909 u14 14) u78 78),Z599,Z599⟩,⟨(R u93 Z1493 93),(R Z5727 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R Z6733 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3651,Z7492,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z4100,(R Z7685 u88 88),Z88⟩,⟨(R u20 Z1009 20),(R (R Z5097 u14 14) u78 78),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1799,Z6150,Z1799,Z1799⟩,⟨Z2779,Z6897,Z2779,Z2779⟩⟩,⟨⟨Z320,Z4404,Z320,Z320⟩,⟨Z1254,Z5224,Z1254,Z1254⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6378,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7106 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z509,Z4769,Z509,Z509⟩,⟨Z1413,Z5537,Z1413,Z1413⟩,⟨(R (R u45 Z2312 45) u61 61),Z6554,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3465,(R Z7406 u80 80),Z3465,Z3465⟩⟩,⟨⟨Z750,(R Z4929 u103 103),Z750,Z750⟩,⟨(R u93 Z1531 93),Z5838,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),Z6774,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3756,Z7517,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4148 u14 14) u78 78),(R Z7740 u64 64),(R u65 Z126 65)⟩,⟨Z1108,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1108,Z1108⟩,⟨(R u44 Z1838 44),Z6224,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6950,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4506,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1333,Z5279,Z1333,Z1333⟩,⟨Z2180,Z6414,Z2180,Z2180⟩,⟨Z3208,(R Z7191 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z545,Z4816,Z545,Z545⟩,⟨(R u60 Z1429 60),Z5603,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2330 45),Z6656,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3542,(R (R Z7428 u80 80) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z797,Z4977,Z797,Z797⟩,⟨(R u93 Z1582 93),(R Z5984 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2557 113),Z6801,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3825,Z7559,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,Z7620,(R u65 Z25 65)⟩,⟨Z962,(R Z5030 u103 103),Z962,Z962⟩,⟨(R (R Z1658 u80 80) u88 88),Z6046,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2628,Z6833,Z2628,Z2628⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4182 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1161,(R (R Z5148 u14 14) u78 78),Z1161,Z1161⟩,⟨(R Z1946 u40 40),Z6286,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2992,Z7003,Z2992,Z2992⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4668,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1362,Z5441,Z1362,Z1362⟩,⟨(R Z2236 u108 108),(R Z6474 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3335,(R Z7294 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z570,Z4854,Z570,Z570⟩,⟨(R u29 Z1475 29),(R Z5682 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2397 45),(R Z6716 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3619,(R Z7476 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4050 u14 14) u78 78),(R (R Z7651 u64 64) u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z997 20),(R (R Z5067 u14 14) u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1755,Z6114,Z1755,Z1755⟩,⟨(R Z2760 u56 56),Z6876,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z289,Z4326,Z289,Z289⟩,⟨(R Z1199 u88 88),(R (R Z5173 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2002 u40 40),(R Z6342 u80 80),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7072 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z483,(R (R Z4753 u14 14) u78 78),Z483,Z483⟩,⟨Z1393,Z5501,Z1393,Z1393⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6514,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3395,(R (R Z7342 u64 64) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z4913 u14 14) u78 78) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),Z5745,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),Z6737,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3677,Z7499,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4130 u14 14) u78 78),Z7691,(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),(R (R Z5104 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,Z6164,Z1815,Z1815⟩,⟨(R u63 Z2807 63),Z6930,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z328,Z4442,Z328,Z328⟩,⟨(R u93 Z1287 93),Z5229,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6386,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3158,(R (R Z7117 u64 64) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z518,Z4773,Z518,Z518⟩,⟨(R u60 Z1417 60),Z5554,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2317 109),(R Z6568 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3495,(R (R Z7410 u64 64) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z773 u80 80),Z4952,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1554 29),Z5956,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),(R Z6782 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3762,Z7522,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4153 u14 14) u78 78),(R Z7762 u64 64),(R u65 Z130 65)⟩,⟨Z1116,(R (R Z5125 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u104 Z1850 104),Z6240,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2893,(R Z6959 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z356,(R Z4524 u103 103),Z356,Z356⟩,⟨Z1342,(R Z5287 u103 103),Z1342,Z1342⟩,⟨(R Z2185 u108 108),Z6430,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7203 u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z550,Z4824,Z550,Z550⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5619,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2335 45),Z6664,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3566,(R (R Z7432 u80 80) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4984,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1604 u127 127),Z5992,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2579 49),Z6807,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3861,(R Z7567 u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3978 u14 14) u78 78),(R Z7629 u64 64),(R u65 Z29 65)⟩,⟨(R Z983 u84 84),Z5040,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6056 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),Z6842,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4196,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1171,(R (R Z5152 u14 14) u78 78),Z1171,Z1171⟩,⟨Z1956,(R Z6298 u80 80),Z1956,Z1956⟩,⟨(R Z2996 u124 124),Z7024,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4736,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1374,Z5459,Z1374,Z1374⟩,⟨(R Z2240 u108 108),(R Z6482 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3353,(R Z7301 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u44 Z578 44),(R Z4878 u103 103),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1485 93),Z5700,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),Z6720,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3635,(R (R Z7482 u64 64) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4066,(R (R Z7659 u64 64) u88 88),(R u65 Z64 65)⟩,⟨(R u20 Z1001 20),(R (R Z5089 u14 14) u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1761,(R Z6124 u88 88),Z1761,Z1761⟩,⟨Z2769,(R Z6886 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z296,Z4336,Z296,Z296⟩,⟨Z1204,(R (R Z5185 u14 14) u78 78),Z1204,Z1204⟩,⟨(R u104 Z2069 104),Z6350,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u60 Z3054 60),(R Z7078 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z495,(R (R Z4757 u14 14) u78 78),Z495,Z495⟩,⟨Z1401,Z5521,Z1401,Z1401⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6528,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3417,(R Z7387 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4919 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5769,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),Z6743,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3688,(R Z7503 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4136 u14 14) u78 78),Z7702,(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R (R Z5108 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z6182,Z1821,Z1821⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6935 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z334,Z4470,Z334,Z334⟩,⟨Z1304,Z5242,Z1304,Z1304⟩,⟨Z2136,Z6396,Z2136,Z2136⟩,⟨(R (R Z3182 u61 61) u64 64),Z7139,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z533,Z4782,Z533,Z533⟩,⟨(R u20 Z1421 20),(R Z5561 u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2321 109),Z6584,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3510,(R Z7418 u80 80),Z3510,Z3510⟩⟩,⟨⟨Z783,(R Z4958 u103 103),Z783,Z783⟩,⟨(R u29 Z1564 29),Z5966,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),(R Z6788 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3767,Z7534,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4158 u14 14) u78 78) u103 103),(R Z7786 u64 64),(R u20 Z160 20)⟩,⟨Z1128,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1128,Z1128⟩,⟨(R u104 Z1857 104),(R Z6248 u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2934 113),(R Z6971 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z364,Z4534,Z364,Z364⟩,⟨Z1347,Z5305,Z1347,Z1347⟩,⟨Z2189,Z6440,Z2189,Z2189⟩,⟨(R u120 Z3305 120),Z7210,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z556,Z4833,Z556,Z556⟩,⟨Z1451,(R Z5630 u103 103),Z1451,Z1451⟩,⟨(R u109 Z2358 109),Z6674,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3578,(R Z7439 u80 80),Z3578,Z3578⟩⟩,⟨⟨Z883,Z4997,Z883,Z883⟩,⟨(R Z1628 u64 64),Z6008,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2591 49),Z6815,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3874,(R Z7575 u88 88),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3879,Z7583,(R u1 Z18 1)⟩,⟨(R Z930 u84 84),Z5007,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1639,Z6020,Z1639,Z1639⟩,⟨(R u113 Z2612 113),(R Z6823 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z178,(R (R Z4166 u14 14) u78 78),(R Z7841 u64 64),Z178⟩,⟨(R Z1145 u88 88),(R (R Z5138 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1873 45),Z6260,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z2962 60),(R Z6980 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z377 u40 40),Z4566,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1354,(R Z5423 u103 103),Z1354,Z1354⟩,⟨Z2209,(R Z6452 u88 88),Z2209,Z2209⟩,⟨Z3318,Z7242,Z3318,Z3318⟩⟩,⟨⟨Z562,Z4842,Z562,Z562⟩,⟨(R (R Z1464 u84 84) u124 124),Z5658,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2384 45),Z6684,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3595,(R Z7447 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z4000,(R Z7638 u88 88),Z35⟩,⟨(R u20 Z990 20),(R (R Z5060 u14 14) u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6080,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2743,Z6851,Z2743,Z2743⟩⟩,⟨⟨Z257,(R Z4224 u103 103),Z257,Z257⟩,⟨Z1187,(R (R Z5160 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1967,(R Z6308 u80 80),Z1967,Z1967⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7035 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z459,Z4741,Z459,Z459⟩,⟨Z1384,Z5476,Z1384,Z1384⟩,⟨(R u44 Z2246 44),(R (R Z6492 u64 64) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3376,Z7311,Z3376,Z3376⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4906 u14 14) u78 78),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1490 93),Z5720,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6728,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3644,(R (R Z7488 u64 64) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R Z7679 u88 88),(R u65 Z69 65)⟩,⟨(R u20 Z1006 20),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1788,Z6136,Z1788,Z1788⟩,⟨(R u120 Z2775 120),Z6892,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z308,Z4374,Z308,Z308⟩,⟨(R u20 Z1213 20),Z5217,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u104 Z2074 104),Z6362,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7094 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4762 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1410,(R Z5534 u103 103),Z1410,Z1410⟩,⟨(R u45 Z2301 45),Z6548,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3462,(R Z7400 u80 80),Z3462,Z3462⟩⟩,⟨⟨Z729,Z4926,Z729,Z729⟩,⟨(R u93 Z1527 93),(R Z5821 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2518 113),Z6753,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3735,(R (R Z7511 u64 64) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4144 u14 14) u78 78),(R Z7732 u64 64),(R u65 Z117 65)⟩,⟨Z1099,(R (R Z5116 u14 14) u78 78),Z1099,Z1099⟩,⟨(R u44 Z1832 44),Z6210,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6946,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4492,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1327,(R Z5260 u103 103),Z1327,Z1327⟩,⟨Z2170,Z6408,Z2170,Z2170⟩,⟨Z3205,(R Z7171 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z542,Z4813,Z542,Z542⟩,⟨(R u60 Z1426 60),Z5599,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2326 109),Z6596,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3533,(R (R Z7423 u80 80) u88 88),Z3533,Z3533⟩⟩,⟨⟨Z794,Z4970,Z794,Z794⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5978,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2554 113),Z6795,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3820,Z7555,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,Z7594,(R u65 Z22 65)⟩,⟨Z934,(R Z5021 u103 103),Z934,Z934⟩,⟨(R Z1655 u80 80),(R Z6028 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2616 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4170 u14 14) u78 78),(R Z7848 u64 64),(R Z188 u84 84)⟩,⟨Z1154,(R (R Z5142 u14 14) u78 78),Z1154,Z1154⟩,⟨(R Z1920 u103 103),Z6278,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2989,Z6992,Z2989,Z2989⟩⟩,⟨⟨(R u104 Z383 104),Z4652,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1358,Z5432,Z1358,Z1358⟩,⟨Z2231,(R Z6460 u88 88),Z2231,Z2231⟩,⟨Z3323,Z7259,Z3323,Z3323⟩⟩,⟨⟨Z566,(R Z4851 u103 103),Z566,Z566⟩,⟨(R u29 Z1470 29),Z5674,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6712 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3615,(R Z7458 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4025,(R Z7643 u88 88),(R u1 Z41 1)⟩,⟨(R u20 Z994 20),(R (R Z5064 u14 14) u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1736,Z6106,Z1736,Z1736⟩,⟨(R Z2756 u56 56),Z6872,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z276,Z4316,Z276,Z276⟩,⟨(R Z1196 u88 88),(R (R (R Z5167 u14 14) u78 78) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1998 u40 40),(R Z6330 u80 80),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3041,(R Z7069 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z479,Z4746,Z479,Z479⟩,⟨Z1390,Z5489,Z1390,Z1390⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6500,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3385,Z7330,Z3385,Z3385⟩⟩,⟨⟨Z605,(R (R Z4910 u14 14) u78 78),Z605,Z605⟩,⟨(R u93 Z1494 93),Z5733,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),Z6734,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3671,Z7495,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4122 u14 14) u78 78),(R (R Z7686 u64 64) u88 88),(R u1 Z89 1)⟩,⟨(R u20 Z1010 20),(R (R Z5100 u14 14) u78 78),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R Z1812 u103 103),Z6154,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2780,Z6899,Z2780,Z2780⟩⟩,⟨⟨Z321,Z4414,Z321,Z321⟩,⟨(R u29 Z1255 29),Z5225,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z6380,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7107 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z510 u78 78),Z4770,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1414,(R Z5543 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2313 109),Z6560,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3467,(R Z7407 u80 80),Z3467,Z3467⟩⟩,⟨⟨Z768,Z4930,Z768,Z768⟩,⟨(R u93 Z1533 93),Z5841,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2524 49),(R Z6779 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3758,Z7519,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4150 u14 14) u78 78),Z7754,(R u65 Z127 65)⟩,⟨Z1109,(R (R Z5120 u14 14) u78 78),Z1109,Z1109⟩,⟨(R u104 Z1845 104),(R Z6232 u64 64),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6953,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z353,Z4516,Z353,Z353⟩,⟨Z1335,Z5283,Z1335,Z1335⟩,⟨Z2182,Z6416,Z2182,Z2182⟩,⟨Z3209,(R Z7192 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z546,Z4817,Z546,Z546⟩,⟨(R u20 Z1430 20),Z5606,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2331 45),Z6658,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3543,(R (R Z7429 u80 80) u88 88),Z3543,Z3543⟩⟩,⟨⟨(R Z798 u14 14),Z4979,(R Z798 u14 14),(R Z798 u14 14)⟩,⟨(R u93 Z1590 93),Z5986,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),Z6803,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3830,(R Z7563 u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3902 u14 14) u78 78),Z7621,(R u65 Z26 65)⟩,⟨Z979,(R Z5034 u103 103),Z979,Z979⟩,⟨Z1659,Z6048,Z1659,Z1659⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6834,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4183 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1167,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1167,Z1167⟩,⟨(R Z1948 u40 40),(R Z6292 u64 64),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2993 u124 124),Z7004,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z406,Z4676,Z406,Z406⟩,⟨Z1363,Z5444,Z1363,Z1363⟩,⟨(R Z2237 u108 108),(R Z6476 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3337,(R (R Z7295 u80 80) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u44 Z572 44),(R Z4868 u103 103),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u29 Z1477 29),Z5688,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6717,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3620,(R Z7477 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4051 u14 14) u78 78),(R Z7654 u88 88),(R u1 Z45 1)⟩,⟨(R u20 Z998 20),(R (R Z5068 u14 14) u78 78),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1756,Z6118,Z1756,Z1756⟩,⟨(R u120 Z2762 120),(R Z6882 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z292,Z4332,Z292,Z292⟩,⟨Z1200,(R (R Z5176 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2003,(R Z6344 u80 80),Z2003,Z2003⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7073 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4754 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1394,Z5509,Z1394,Z1394⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6518,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3397,Z7356,Z3397,Z3397⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4914 u14 14) u78 78),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1499 93),(R Z5753 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2510 113),Z6738,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3680,(R Z7500 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4132 u14 14) u78 78),Z7695,(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R (R Z5105 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),Z6170,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2810 u56 56),(R Z6932 u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z329,Z4444,Z329,Z329⟩,⟨(R u93 Z1292 93),Z5230,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6388,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7126,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z519,Z4777,Z519,Z519⟩,⟨(R u20 Z1418 20),Z5557,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2318 109),Z6578,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3498,(R (R Z7411 u80 80) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z774 u80 80),Z4953,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1555 29),Z5958,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R Z6783 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3763,Z7525,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4154 u14 14) u78 78),(R Z7768 u64 64),Z141⟩,⟨Z1117,(R (R Z5127 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u104 Z1851 104),Z6242,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2895 49),Z6965,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z358,Z4526,Z358,Z358⟩,⟨Z1344,(R Z5290 u103 103),Z1344,Z1344⟩,⟨(R Z2186 u108 108),Z6432,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7205,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,Z4828,Z551,Z551⟩,⟨Z1440,Z5620,Z1440,Z1440⟩,⟨(R u45 Z2337 45),Z6666,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3572,(R (R (R Z7433 u64 64) u80 80) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4986,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5994,Z1606,Z1606⟩,⟨(R u49 Z2586 49),Z6809,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3866,(R Z7569 u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3979 u14 14) u78 78),Z7630,(R u65 Z30 65)⟩,⟨(R Z984 u84 84),Z5042,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6058,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2708 113),Z6843,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4198,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1172,(R (R Z5155 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1957,(R Z6300 u80 80),Z1957,Z1957⟩,⟨(R Z2998 u124 124),(R Z7026 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4737,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,Z5464,Z1376,Z1376⟩,⟨Z2241,(R Z6484 u88 88),Z2241,Z2241⟩,⟨Z3359,(R Z7304 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u44 Z580 44),(R Z4881 u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1486 93),(R Z5709 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,Z6721,Z2435,Z2435⟩,⟨Z3637,(R Z7484 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4070,(R Z7673 u88 88),(R u65 Z65 65)⟩,⟨(R u20 Z1002 20),(R (R Z5090 u14 14) u78 78),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1762,Z6126,Z1762,Z1762⟩,⟨Z2770,Z6887,Z2770,Z2770⟩⟩,⟨⟨(R Z297 u78 78),(R Z4338 u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u20 Z1206 20),Z5208,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6352,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7080 u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z499,(R (R Z4758 u14 14) u78 78),Z499,Z499⟩,⟨Z1406,(R Z5524 u103 103),Z1406,Z1406⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z6532 u64 64),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3422,Z7390,Z3422,Z3422⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4922,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),Z5772,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2514 113),Z6744,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3719,(R Z7506 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4138 u14 14) u78 78),(R Z7704 u64 64),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R (R Z5109 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,(R Z6186 u88 88),Z1822,Z1822⟩,⟨(R u120 Z2867 120),(R Z6936 u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z340,Z4472,Z340,Z340⟩,⟨Z1307,Z5245,Z1307,Z1307⟩,⟨(R u44 Z2150 44),(R Z6400 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3183 u61 61),Z7143,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z534,Z4799,Z534,Z534⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5572,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2322 109),Z6586,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3512,(R Z7419 u80 80),Z3512,Z3512⟩⟩,⟨⟨Z784,Z4961,Z784,Z784⟩,⟨(R u29 Z1565 29),(R Z5970 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2550 113),(R Z6791 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3773,Z7536,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4159 u14 14) u78 78) u103 103),Z7789,Z163⟩,⟨Z1140,(R (R Z5131 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1860,Z6250,Z1860,Z1860⟩,⟨Z2942,(R Z6973 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z365,Z4536,Z365,Z365⟩,⟨Z1348,Z5418,Z1348,Z1348⟩,⟨(R u44 Z2197 44),Z6442,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3306,(R Z7227 u88 88),Z3306,Z3306⟩⟩,⟨⟨Z557,Z4836,Z557,Z557⟩,⟨(R Z1460 u84 84),Z5633,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2360 109),Z6678,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3589,(R Z7441 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u20 Z894 20),Z5000,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1629 u64 64),Z6010,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2602 113),(R Z6817 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3875,(R Z7576 u88 88),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,Z7586,(R u65 Z19 65)⟩,⟨(R Z931 u84 84),Z5010,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1645,Z6022,Z1645,Z1645⟩,⟨(R u113 Z2613 113),(R Z6824 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z180,(R (R Z4167 u14 14) u78 78),(R Z7842 u64 64),Z180⟩,⟨Z1146,(R (R Z5139 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z6270,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2978,(R (R Z6981 u64 64) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z378 u40 40),Z4568,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1355,Z5425,Z1355,Z1355⟩,⟨Z2215,(R Z6454 u88 88),Z2215,Z2215⟩,⟨Z3319,Z7243,Z3319,Z3319⟩⟩,⟨⟨Z563,Z4844,Z563,Z563⟩,⟨(R (R Z1465 u84 84) u124 124),Z5666,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6686 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3596,(R Z7450 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4006,(R Z7640 u88 88),(R u1 Z36 1)⟩,⟨(R u20 Z991 20),(R (R Z5061 u14 14) u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1712,Z6082,Z1712,Z1712⟩,⟨Z2744,Z6854,Z2744,Z2744⟩⟩,⟨⟨Z263,Z4232,Z263,Z263⟩,⟨Z1192,(R (R Z5163 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1969,(R Z6316 u80 80),Z1969,Z1969⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7036 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z462,(R Z4743 u103 103),Z462,Z462⟩,⟨Z1385,Z5479,Z1385,Z1385⟩,⟨(R u44 Z2247 44),Z6494,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3378,Z7316,Z3378,Z3378⟩⟩,⟨⟨Z593,(R (R Z4907 u14 14) u78 78),Z593,Z593⟩,⟨(R u93 Z1491 93),(R Z5725 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2491 49),Z6729,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3645,(R Z7489 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4094,(R Z7680 u88 88),(R u65 Z70 65)⟩,⟨(R u20 Z1007 20),(R (R Z5095 u14 14) u78 78),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1789,Z6146,Z1789,Z1789⟩,⟨(R u120 Z2776 120),Z6895,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z309,Z4378,Z309,Z309⟩,⟨Z1215,Z5220,Z1215,Z1215⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6366,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z7095 u88 88),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4763 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1411,Z5535,Z1411,Z1411⟩,⟨(R u45 Z2305 45),Z6550,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3463,(R Z7402 u80 80),Z3463,Z3463⟩⟩,⟨⟨Z747,Z4927,Z747,Z747⟩,⟨(R u93 Z1528 93),(R Z5823 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),(R Z6764 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3738,Z7513,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4146 u14 14) u78 78),Z7735,(R u65 Z118 65)⟩,⟨Z1102,(R (R Z5117 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u44 Z1833 44),Z6212,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z6947 u88 88),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4494,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1329,Z5263,Z1329,Z1329⟩,⟨Z2171,Z6410,Z2171,Z2171⟩,⟨Z3206,(R Z7172 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z543,Z4814,Z543,Z543⟩,⟨(R u20 Z1427 20),(R Z5600 u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2328 109),(R Z6600 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3536,(R (R Z7424 u80 80) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z795,(R Z4971 u103 103),Z795,Z795⟩,⟨(R u93 Z1580 93),Z5980,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),Z6797,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3821,(R Z7556 u64 64),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,Z7599,(R u65 Z23 65)⟩,⟨Z936,Z5027,Z936,Z936⟩,⟨(R (R Z1656 u80 80) u88 88),Z6030,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),Z6829,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z189,(R (R Z4171 u14 14) u78 78),(R Z7852 u64 64),Z189⟩,⟨Z1155,(R (R Z5143 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1924,Z6282,Z1924,Z1924⟩,⟨Z2990,Z6995,Z2990,Z2990⟩⟩,⟨⟨(R u104 Z386 104),Z4656,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1359,Z5437,Z1359,Z1359⟩,⟨Z2232,(R Z6470 u88 88),Z2232,Z2232⟩,⟨Z3325,Z7284,Z3325,Z3325⟩⟩,⟨⟨Z567,Z4852,Z567,Z567⟩,⟨(R u29 Z1473 29),Z5675,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),Z6713,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3617,(R Z7459 u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4028,(R Z7646 u88 88),(R u1 Z42 1)⟩,⟨(R u20 Z995 20),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1749,(R Z6110 u80 80),Z1749,Z1749⟩,⟨(R Z2757 u56 56),(R Z6873 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z283,Z4318,Z283,Z283⟩,⟨(R Z1197 u88 88),(R (R (R Z5170 u14 14) u78 78) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1999 u40 40),(R Z6334 u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3045,(R (R Z7070 u80 80) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z481 u14 14),Z4749,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1391,Z5492,Z1391,Z1391⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6510,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3390,(R Z7337 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4911 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1495 93),Z5736,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),Z6735,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3672,Z7496,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4123 u14 14) u78 78),(R (R Z7687 u64 64) u88 88),(R u1 Z90 1)⟩,⟨(R u20 Z1014 20),(R (R Z5102 u14 14) u78 78),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R Z1813 u103 103),Z6156,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2785,(R Z6902 u80 80),Z2785,Z2785⟩⟩,⟨⟨Z323,Z4422,Z323,Z323⟩,⟨(R u93 Z1281 93),(R Z5227 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z6382,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7112 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z511 u78 78),Z4771,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u20 Z1415 20),Z5544,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2314 109),Z6564,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3472,(R Z7408 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R Z771 u80 80),Z4932,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1535 93),Z5845,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),(R Z6780 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3759,Z7520,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4151 u14 14) u78 78),(R Z7758 u64 64),(R u65 Z128 65)⟩,⟨Z1111,(R (R Z5121 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1847,(R Z6236 u80 80),Z1847,Z1847⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6956,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z354,Z4518,Z354,Z354⟩,⟨Z1336,(R Z5285 u103 103),Z1336,Z1336⟩,⟨(R Z2183 u108 108),Z6426,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7199 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z547,Z4819,Z547,Z547⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5610,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2332 45),Z6660,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3563,(R (R Z7430 u80 80) u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4980,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5988,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,(R Z6805 u64 64),Z2575,Z2575⟩,⟨Z3854,Z7564,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3973,(R Z7622 u64 64),(R u65 Z27 65)⟩,⟨Z980,Z5036,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6050,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 Z2660 120),Z6837,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4184 u14 14) u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1169,(R (R Z5150 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u104 Z1951 104),(R Z6294 u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2994 u124 124),Z7007,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4733 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,Z5448,Z1369,Z1369⟩,⟨(R Z2238 u108 108),(R Z6478 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3339,(R Z7296 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u44 Z574 44),Z4874,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5693,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2409 109),Z6718,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3632,(R (R Z7478 u64 64) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4052 u14 14) u78 78),(R Z7655 u88 88),(R u65 Z62 65)⟩,⟨(R u20 Z999 20),(R (R Z5071 u14 14) u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1759,Z6120,Z1759,Z1759⟩,⟨(R u120 Z2764 120),(R Z6883 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4333,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u20 Z1202 20),(R (R Z5178 u14 14) u78 78),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u104 Z2067 104),(R (R Z6346 u64 64) u80 80),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z3049 u124 124),(R Z7076 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z488,(R (R Z4755 u14 14) u78 78),Z488,Z488⟩,⟨Z1395,Z5514,Z1395,Z1395⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6520,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3412,Z7364,Z3412,Z3412⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4915 u14 14) u78 78),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1500,(R Z5766 u103 103),Z1500,Z1500⟩,⟨(R u113 Z2511 113),Z6739,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3682,(R Z7501 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4134 u14 14) u78 78),(R Z7696 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,(R Z6174 u80 80),Z1818,Z1818⟩,⟨(R u120 Z2817 120),(R Z6933 u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z331,Z4462,Z331,Z331⟩,⟨(R u93 Z1293 93),Z5240,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6392,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7128,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4778,Z522,Z522⟩,⟨Z1419,(R Z5559 u103 103),Z1419,Z1419⟩,⟨(R u109 Z2319 109),Z6580,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3501,(R Z7412 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z776,Z4954,Z776,Z776⟩,⟨(R u29 Z1556 29),Z5960,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R Z6784 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3764,Z7528,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4155 u14 14) u78 78),Z7782,(R u20 Z158 20)⟩,⟨Z1119,(R (R Z5128 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1854,Z6244,Z1854,Z1854⟩,⟨(R u113 Z2921 113),Z6966,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z359,Z4530,Z359,Z359⟩,⟨Z1345,Z5292,Z1345,Z1345⟩,⟨Z2187,Z6434,Z2187,Z2187⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7206,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z554,(R Z4830 u103 103),Z554,Z554⟩,⟨Z1442,Z5623,Z1442,Z1442⟩,⟨(R u109 Z2356 109),Z6668,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3574,(R Z7435 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4991,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1623,Z5996,Z1623,Z1623⟩,⟨(R u49 Z2587 49),Z6812,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3868,(R Z7572 u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3980 u14 14) u78 78),(R Z7631 u64 64),(R u65 Z31 65)⟩,⟨(R Z985 u84 84),Z5049,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6066,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2713 113),Z6846,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4208,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1173,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1173,Z1173⟩,⟨(R u104 Z1962 104),(R (R Z6302 u80 80) u88 88),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2999,Z7027,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),Z4738,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,(R Z5465 u103 103),Z1380,Z1380⟩,⟨(R u44 Z2243 44),(R Z6486 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3372,(R Z7305 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u44 Z581 44),Z4887,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1487 93),Z5710,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2459 u40 40) u64 64),Z6722,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3639,(R (R Z7485 u64 64) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,(R Z7675 u88 88),(R u65 Z66 65)⟩,⟨(R u20 Z1003 20),(R (R Z5091 u14 14) u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1763,Z6128,Z1763,Z1763⟩,⟨(R u120 Z2771 120),Z6888,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4340 u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u20 Z1207 20),Z5211,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u104 Z2071 104),(R Z6354 u88 88),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u60 Z3056 60),(R (R Z7081 u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z500,(R (R Z4759 u14 14) u78 78),Z500,Z500⟩,⟨Z1407,Z5526,Z1407,Z1407⟩,⟨(R u44 Z2264 44),Z6534,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3424,(R Z7397 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4923,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5781,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),Z6746,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3725,(R Z7507 u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4140 u14 14) u78 78),Z7721,(R u1 Z104 1)⟩,⟨Z1095,(R (R Z5110 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u44 Z1826 44),Z6194,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2868 120),(R Z6940 u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z343,Z4474,Z343,Z343⟩,⟨Z1321,Z5247,Z1321,Z1321⟩,⟨(R u44 Z2151 44),(R Z6402 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3195,(R Z7162 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z536,Z4802,Z536,Z536⟩,⟨(R u60 Z1423 60),Z5587,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2323 109),Z6588,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3528,(R Z7420 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z785,Z4964,Z785,Z785⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5972 u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2551 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3810,(R Z7538 u64 64),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z172,(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z7795 u64 64),Z172⟩,⟨(R Z1142 u88 88),(R (R Z5132 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1863 104),Z6252,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2946,(R Z6976 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z367,Z4546,Z367,Z367⟩,⟨Z1349,Z5419,Z1349,Z1349⟩,⟨(R u44 Z2198 44),Z6444,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u120 Z3310 120),(R (R Z7237 u64 64) u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z559,Z4838,Z559,Z559⟩,⟨(R (R Z1461 u84 84) u124 124),Z5645,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2361 109),Z6680,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3591,(R Z7442 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z908,Z5002,Z908,Z908⟩,⟨(R Z1630 u64 64),Z6012,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2603 113),(R Z6818 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3876,(R (R Z7577 u64 64) u88 88),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31328 ok31328)
